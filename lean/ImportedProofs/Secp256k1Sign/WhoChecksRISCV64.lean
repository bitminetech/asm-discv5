import ImportedProofs.Secp256k1Sign.WhoSignedRISCV64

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


open Crypto.ARM64.Imported (caller_region_contains_offset)

theorem Across.certified {sig} (h : Across s i t u) (valid : i.layout.Valid i.send)
    (old : Certified i pt keys sig u.mem) : Certified i pt keys sig t.mem := by
  have room := valid.room
  have point : Within (pointArea i) i.layout.scratch :=
    offset_within (off := 13128) (n := 33) valid.scratch.1 (by omega) (by decide)
  have signature : Within (signatureArea i) i.layout.scratch :=
    offset_within (off := 1296) (n := 64) valid.scratch.1 (by omega) (by decide)
  have key : Within (materialArea i) i.layout.scratch :=
    offset_within (off := 13064) (n := 32) valid.scratch.1 (by omega) (by decide)
  refine ⟨old.state.keep valid (fun q hit => h.mem q (.inl hit)),
    old.keys.transfer valid (fun q hit => h.mem q (.inl (.inr (key.2 q hit)))),
    PacketEncode.Bytes.transfer old.signature ?_,old.point.transfer ?_⟩
  · intro b hb
    have addr : i.layout.header.base + 96 = (signatureArea i).base := by
      change i.layout.scratch.base + 1200 + 96 = i.layout.scratch.base + 1296
      rw [BitVec.add_assoc];rfl
    rw [addr]
    exact h.mem _ (.inl (.inr (signature.2 _ (caller_region_contains_offset _ signature.1 b
      (by change b < 64; simpa only [Vector.length_toList] using hb)))))
  · intro b hb
    exact h.mem _ (.inl (.inr (point.2 _ (caller_region_contains_offset _ point.1 b
      (by change b < 33; simpa only [Vector.length_toList] using hb)))))

theorem Across.after_sign (h : Across s i t u) (old : AfterSign s i j pt keys u) :
    AfterSign s i j pt keys t :=
  ⟨old.key,old.wait,old.derived,h.intact old.kept,
    ⟨h.active old.active.toActive,(h.reg _).trans old.active.header⟩,h.pc.trans old.pc,
    old.used.keep old.kept.valid (fun q hit => h.mem q (.inl hit)),
    fun sig eq => h.certified old.kept.valid (old.cert sig eq)⟩

theorem Across.at_sign (h : Across s i t u) (old : AtSign l s i j pt keys v u) :
    AtSign l s i j pt keys v t := by
  have a := old.call
  have b := a.args
  have same := fun q hit => h.mem q (.inl hit)
  exact ⟨old.before,old.derived,old.ip,⟨h.active a.toActive,h.pc.trans a.pc,
    (h.reg _).trans a.back,(h.reg _).trans a.header,⟨(h.reg _).trans b.key,
    (h.reg _).trans b.challenge,(h.reg _).trans b.ephemeral,(h.reg _).trans b.destination,
    (h.reg _).trans b.output,b.data.keep old.kept.valid old.before.wait same⟩⟩,
    h.intact old.kept,fun q hit => (same q hit).trans (old.prior q hit)⟩

theorem Across.signed (h : Across s i t u) (ip : u.pc = s.pc + 214) :
    Across s i (signedTest.step t) (signedTest.step u) := by
  rw [signed_check t _ (h.pc.trans ip),signed_check u _ ip,h.reg 10#5]
  exact ⟨rfl,h.reg,h.mem⟩

structure SignStart (r : Runtime layout ordinary) (i : Input) (j : Nat)
    (pt : Vector UInt8 33) (keys : SessionKeys) (c : Invocation program) (u t : CPU) : Prop where
  live : Running r c.entered t
  view : Window r i c.layout c.ordinary
  access : SignAccess c r.initial i
  site : AtSign r.link r.initial i j pt keys u c.cpu

theorem AtSign.start (h : AtSign r.link r.initial i j pt keys u t)
    (live : Running r c.entered t) (w : Window r i c.layout c.ordinary)
    (access : SignAccess c r.initial i) : SignStart r i j pt keys c u t :=
  ⟨live,w,access,(w.cross live.mapped c.resources.copies.view).flip.at_sign h⟩

end Discv5.OnWhoareyou.RISCV64
