"""Create the post-build dependency auditor. All declarations are read from kernel-checked modules."""
import argparse, json
from pathlib import Path
DIR = Path(__file__).resolve().parent
P = 'HexMesh.Cone.'
W = P + 'Collar.Window.'
O = P + 'Shell.Original.'
C = P + 'Trilinear.Shape.Cols.'
R = P + 'Relayer.'
D = P + 'Shell.Adaptive.'
SHARED = [P+'Axes.cross', D+'weights']
JOINT = [W+'triCore', W+'tridentJoin', D+'Double.merged']
BASE = [P+'Axes.pairedFull', D+'Plain.project']
RAW = W+'rawPairs'
RULES = [
    (O+'trident_intact', SHARED+JOINT+[O+'quality_finish'], BASE+[RAW]),
    (RAW, SHARED+BASE, JOINT),
    (O+'plain544_intact', SHARED+BASE+[O+'finish'], JOINT+[O+'quality_finish']),
    (O+'common_bounds', SHARED+BASE+JOINT+[RAW,O+'trident_intact',O+'quality_finish'], []),
    (W+'twoCores', SHARED+BASE+JOINT, []),
    (R+'relayer', [R+'carry_mesh', P+'Mesh.transport', R+'pull_row'], [O+'trident_intact'])]
ROOTS = [O+'trident_intact', O+'plain544_intact', O+'common_bounds', RAW, W+'twoCores', W+'paired_shells',
         W+'triCore', W+'tridentJoin', O+'quality_finish', P+'Paper.common_point_iff', P+'Paper.one_tick_iff',
         P+'Paper.agreement', P+'Paper.counts', P+'Trilinear.Shape.wall_limit',
         C+'face_floor', C+'bound_at_face', C+'s08_corner', C+'normal_corner', C+'optimal_completion',
         R+'on_new_cap', R+'pull_scale', R+'moved_corner', R+'two_steps', R+'pull_row', R+'coherent',
         R+'carry_mesh', R+'relayer',
         'FiniteOrbit.allFinite', 'FiniteOrbit.signatureCounts', 'FiniteOrbit.witnessChecks',
         'ThinSample.slab', 'ThinSample.spanRatio',
         'LargeRows.positive_determinants', 'LargeRows.conjugate', 'LargeRows.twelve_rays',
         'LargeRows.collar_rows', 'LargeRows.first_collar', 'LargeRows.second_collar', 'LargeRows.nested']
def render(mods, roots, rules):
    def args(xs):
        return ',\n    '.join(json.dumps(x) for x in xs)
    imports = ''.join(f'import {n}\n' for n in mods)
    template = (DIR / 'audit-template.txt').read_text()
    expr = ',\n        '.join('(' + ', '.join(map(json.dumps, row)) + ')' for row in rules)
    return imports + template.replace('%MODULES%', args(mods)).replace('%ROOTS%', args(roots)).replace('%RULES%',expr)
def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--src', type=Path, default=Path('formal'))
    p.add_argument('--output', type=Path, default=Path('Audit.lean'))
    p.add_argument('--smoke',action='store_true')
    a=p.parse_args()
    if a.smoke:
        s=render(['Geometry','LargeRows','ThinSample','FiniteOrbit','Cone.MeshChange'],
             ['LargeRows.twelve_rays','ThinSample.spanRatio','FiniteOrbit.signatureCounts',P+'Mesh.transport'],
             [(P+'Mesh.transport',[P+'Proj.body_eq'],['FiniteOrbit.signatureCounts'])])
    else:
        names=sorted(str(x.relative_to(a.src).with_suffix('')).replace('/','.') for x in a.src.rglob('*.lean'))
        assert len(names)==422
        s=render(names,ROOTS,RULES)
    a.output.write_text(s)
if __name__=='__main__':main()
