import ImportedProofs.Secp256k1Sign.InitLoadedARM64

namespace Discv5.Init.ARM64

open Arm64 Crypto.ARM64.Imported
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordBuild.Change (window)
open Discv5.Baseline (Address)

set_option maxRecDepth 49000
set_option maxHeartbeats 4400000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel} {s t u v last : State}
    {a : Config} {d : Fn} {z : StageStates} {tr : StageTrace}

variable {j : Journey} {xs : ChildTrace}

theorem Recorded.installed (h : Recorded g label s a j xs) (access : Resources g label s a)
    (text : TextLoans g label s a) (initial : Installed p.link f.base s)
    {b : Block} (member : b ∈ path (route a)) :
    Installed p.link f.base (j b) := by
  have active := h.loaded access text member
  refine ⟨initial.fit,initial.aligned,fun i hi => (active i hi).1,?_⟩
  exact (allPerm_true_iff _ (·.x) _ _).mpr fun i hi => (active i hi).2

theorem Recorded.fetch (h : Recorded g label s a j xs) (access : Resources g label s a)
    (text : TextLoans g label s a) (initial : Installed p.link f.base s)
    {b : Block} (member : b ∈ path (route a)) {n : Nat} {op : Instr}
    (code : (n,op) ∈ Init.ARM64.located p.link b) :
    let pc := f.base + BitVec.ofNat 64 n
    pc.toNat % 4 = 0 ∧ (j b).mem.canExec pc 4 = true ∧ Arm64.decode ((j b).mem.read32 pc) = some op :=
  (h.installed access text initial member).fetch b code

end Discv5.Init.ARM64
