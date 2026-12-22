import ImportedProofs.Secp256k1Sign.WhoAtSignRISCV64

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


open EthLibIdentity.Networking.Discv5 (SessionKeys)
open Discv5.SendMessage (Changes)
attribute [local irreducible] publicKey ephemeral IDSign.reference DeriveKeys.reference
variable {keys : SessionKeys}


variable {program : IDSign.RISCV64.LinkLayout} {c : Invocation program}

structure SignAccess (c : Invocation program) (s : CPU) (i : Input) : Prop where
  stack : Within (IDSign.RISCV64.stack c.cpu) i.layout.stack
  seen : ∀ q, held i q → c.layout.observed q
  queue : ∀ q, i.layout.actions.Contains q → c.layout.observed q
  saved : ∀ b < 104, c.layout.observed (frameSP s + BitVec.ofNat 64 b)
  free : ∀ b < 104, ¬held i (frameSP s + BitVec.ofNat 64 b)

theorem AtSign.advance {env tick tr steps out} (h : AtSign l s i j pt keys t c.cpu)
    (a : SignAccess c s i)
    (run : c.Scheduled env tick tr steps out v) :
    AfterSign s i j pt keys (signedTest.step v) := by
  have kept := h.kept.sign h.call run a.free a.stack a.queue a.saved
  obtain ⟨active,header,signed,effect,test⟩ :=
    h.call.leave run kept.valid a.stack a.seen
  obtain ⟨used,cert⟩ := h.result signed effect
  rw [test]
  exact ⟨h.before.key,h.before.wait,h.derived,⟨kept.valid,kept.queue,kept.saved⟩,
    ⟨⟨active.stack,active.slot,active.state,active.challenge,active.work⟩,header⟩,
    rfl,used,cert⟩

end Discv5.OnWhoareyou.RISCV64
