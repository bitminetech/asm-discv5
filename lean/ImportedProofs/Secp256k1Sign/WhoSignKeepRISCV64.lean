import ImportedProofs.Secp256k1Sign.WhoRejectRISCV64
import ImportedProofs.Secp256k1Sign.WhoCertified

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


open Discv5.SendMessage (offset_within)
open Discv5.IDSign.RISCV64 (Invocation)

theorem Intact.sign {program} {c : Invocation program} {env x tr steps out}
    (h : Intact s i c.cpu) (site : SigningCall l s i j pt c.cpu)
    (run : c.Scheduled env x tr steps out v)
    (free : ∀ b < 104, ¬held i (frameSP s + BitVec.ofNat 64 b))
    (sub : Within (IDSign.RISCV64.stack c.cpu) i.layout.stack)
    (queue : ∀ q, i.layout.actions.Contains q → c.layout.observed q)
    (saved : ∀ b < 104, c.layout.observed (frameSP s + BitVec.ofNat 64 b)) :
    Intact s i v := by
  have room := h.valid.room
  have area : Within (signatureArea i) i.layout.scratch :=
    offset_within (off := 1296) (n := 64) h.valid.scratch.1 (by omega) (by decide)
  have output : IDSign.RISCV64.output c.cpu = signatureArea i := by
    rw [IDSign.RISCV64.output,site.args.output]
    rfl
  refine ⟨h.valid,h.queue.trans (site.actions run h.valid sub queue),?_⟩
  rintro q ⟨b,hb,rfl⟩
  let q := frameSP s + BitVec.ofNat 64 b
  have outside : ¬(IDSign.RISCV64.output c.cpu).Contains q := by
    rw [output]
    exact fun hit => free b hb (.inr (area.2 _ hit))
  have stack : ¬(IDSign.RISCV64.stack c.cpu).Contains q := by
    rw [IDSign.RISCV64.stack,site.stack]
    exact below_saved (frameSP s) 2416 b (by omega)
  exact (run.1.post.2.2.2.frame q (saved b hb) stack outside).trans (h.saved q ⟨b,hb,rfl⟩)

end Discv5.OnWhoareyou.RISCV64
