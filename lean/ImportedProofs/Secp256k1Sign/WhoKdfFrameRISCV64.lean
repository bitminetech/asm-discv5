import ImportedProofs.Secp256k1Sign.WhoPreparedRISCV64

namespace Discv5.OnWhoareyou.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState SamePermission)
open Discv5.Bucket.RISCV64 (Placement)
open Discv5.RecordChange.RISCV64 (projection)
open Discv5.RecordBuild.RISCV64 (wrapperObservations)

set_option maxRecDepth 54000
set_option maxHeartbeats 4400000

variable {layout : TranslatedMemory} {ordinary : Addr → Prop} {r : Runtime layout ordinary}
    {p : Placement} {m n z : RegisterMachine} {s t : CPU} {i k : Input}
    {xs : List RequestFind.RISCV64.Access}


open Discv5.PacketEncode.RISCV64 (translation)
open Discv5.RecordChange.RISCV64 (projection)

variable {j : Nat} {side : Party} {u : CPU} {pt qt : Vector UInt8 33}
    {a b : PartySpace} {ev : List Copy.RISCV64.Access}
    {other : TranslatedMemory} {memory} {d : Runtime other memory}
    {m' n' z' : RegisterMachine}

open Discv5.SendMessage (Within)
open Discv5.DeriveKeys.RISCV64 (Completed)
variable {v : CPU} {l : LinkLayout}

theorem Intact.derive (h : Intact s i u) (site : DeriveCall l s i j u)
    (w : waiting i = some j) (run : Completed u v)
    (free : ∀ b < 104, ¬held i (frameSP s + BitVec.ofNat 64 b))
    (sub : Within (DeriveKeys.RISCV64.stack u) i.layout.stack) : Intact s i v := by
  have cells := run.outcome
  rw [site.ptr] at cells
  have a := loan h.valid w
  refine ⟨h.valid,h.queue.trans (site.actions a run h.valid sub),?_⟩
  rintro q ⟨b,hb,rfl⟩
  let q := frameSP s + BitVec.ofNat 64 b
  have outside : ¬(keyBuffers i j).output.Contains q :=
    fun hit => free b hb (.inr (a.keys.2 q hit))
  have stack : ¬(DeriveKeys.RISCV64.stack u).Contains q := by
    rw [DeriveKeys.RISCV64.stack,DeriveKeys.RISCV64.frameSP,site.stack,BitVec.sub_sub]
    exact below_saved (frameSP s) 2256 b (by omega)
  have same := cells.outside q stack (fun _ => outside)
  exact (Crypto.ARM64.Imported.read8_of_cell q same).trans (h.saved q ⟨b,hb,rfl⟩)

end Discv5.OnWhoareyou.RISCV64
