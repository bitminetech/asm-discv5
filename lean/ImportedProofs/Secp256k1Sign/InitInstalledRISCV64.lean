import ImportedProofs.Secp256k1Sign.InitLoadedRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.RecordBuild.Change (window)
open Discv5.Baseline (Address)

set_option maxRecDepth 49000
set_option maxHeartbeats 4400000
attribute [local irreducible] reference nodeId RecordBuild.reference RecordBuild.signature

variable {f : Frame} {p : LeafPlan f} {g : TablePlan p} {label : SeedLabel} {s t u v last : CPU}
    {a : Config} {d : Fn} {z : StageStates} {tr : StageTrace}

open Crypto.RISCV64.SailPort
open Discv5.LogDistance.RISCV64 (Site)
open Discv5.Reseed.RISCV64 (WrapperFetchPermission)

variable {j : Journey} {xs : ChildTrace}

theorem Recorded.installed (h : Recorded g label s a j xs) (access : Resources g label s a)
    (text : TextLoans g label s a) (initial : Installed p.link f.base s)
    {b : Block} (member : b ∈ path (route a)) :
    Installed p.link f.base (j b) := by
  have active := h.loaded access text member
  exact initial.active (fun i hi => (active i hi).2)
    (fun i hi => (active i hi).1.trans (text.first.initial i hi).1.symm)

theorem Recorded.fetch (h : Recorded g label s a j xs) (access : Resources g label s a)
    (text : TextLoans g label s a) (initial : Installed p.link f.base s)
    {b : Block} (member : b ∈ path (route a)) {op : Site}
    (code : op ∈ block p.link (cap4 a) (cap6 a) b) :
    let pc := f.base + BitVec.ofNat 64 op.offset
    pc.toNat % 2 = 0 ∧ WrapperFetchPermission {j b with pc := pc} ∧
      instructionBits (j b).mem pc = op.encoding.fetchResult :=
  (h.installed access text initial member).instructions _ (block_member _ _ _ _ code)

end Discv5.Init.RISCV64
