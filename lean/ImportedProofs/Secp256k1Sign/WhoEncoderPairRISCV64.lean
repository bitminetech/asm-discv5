import ImportedProofs.Secp256k1Sign.WhoAfterEncodeRISCV64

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

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Discv5.RecordChange.RISCV64 (Projected)
open Discv5.Reseed.RISCV64 (projectedCPU projectedMemory)
open Discv5.PacketEncode.RISCV64 (ramView)
open EthLibIdentity.Networking.Discv5 (SessionKeys)

attribute [local irreducible] publicKey ephemeral DeriveKeys.reference IDSign.reference
variable {keys keys' : SessionKeys} {sig sig' : ByteArray} {v : CPU} {w w' : RegisterMachine}


open Discv5.PacketEncode.RISCV64 (Entry Execution Outcome LinkedImage Restored checkTrace)
open Discv5.LogDistance.RISCV64 (link)
open private reg_eq from ImportedProofs.Secp256k1Sign.WhoPartiesRISCV64
variable {linked : LinkedImage} {code : Addr → Prop}

attribute [local irreducible] PacketEncode.reference PacketEncode.resultBytes

open Discv5.PacketEncode (packetScope)
open Discv5.PacketEncode.RISCV64 (instructionBound)
open Discv5.Reseed.RISCV64 (PeerWrite)

theorem AtEncoder.return_pc (x : AtEncoder r i j pt keys sig s m n) :
    link n = r.initial.pc + 458 := by
  have start : Running r n (encoderEntry r.link r.initial s) := x.issued.running
  have ra : n.regs.get? .x1 = some ((encoderEntry r.link r.initial s).reg 1) :=
    reg_eq (start.mapped.regs.gprs 1)
  rw [link,ra,Option.getD_some,x.start.call.back]

theorem AtEncoder.pair (x : AtEncoder r i j pt keys sig s m n)
    (y : AtEncoder d k j qt keys' sig' t m' n')
    (vi : i.Valid) (vk : k.Valid) (wi : waiting i = some j) (wk : waiting k = some j)
    (common : Common r d) (pub : EncoderPublic i k j)
    (l : EncoderRights r p a linked code i j pt keys sig n)
    (f : EncoderRights d p b linked code k j qt keys' sig' n')
    (one two : Nat → Option (PeerWrite
      (translation p (packetScope (encoder i j) i.layout.frame (SendMessage.encoderLoan i.layout code)).protected
        (packetScope (encoder i j) i.layout.frame (SendMessage.encoderLoan i.layout code)).exclusive) p.ordinary))
    (tick tick' : Nat) :
    ∃ xs ys z z' w w',
      Execution linked p (target r.link r.initial.pc .encode) (encoder i j) i.layout.frame
        (packet i j pt keys sig) (SendMessage.encoderLoan i.layout code) one tick n xs z ∧
      Execution linked p (target r.link r.initial.pc .encode) (encoder i j) i.layout.frame
        (packet k j qt keys' sig') (SendMessage.encoderLoan i.layout code) two tick' n' ys z' ∧
      AtSend r i j pt keys sig (projection layout z (encoderEntry r.link r.initial s)) z w ∧
      AtSend d k j qt keys' sig' (projection other z' (encoderEntry d.link d.initial t)) z' w' ∧
      xs.steps (checkTrace linked p (target r.link r.initial.pc .encode) (encoder i j) n
        (packet i j pt keys sig)).length ≤ instructionBound (packet i j pt keys sig) ∧
      ys.steps (checkTrace linked p (target r.link r.initial.pc .encode) (encoder i j) n'
        (packet k j qt keys' sig')).length ≤ instructionBound (packet k j qt keys' sig') ∧
      xs.observe (checkTrace linked p (target r.link r.initial.pc .encode) (encoder i j) n
        (packet i j pt keys sig)) =
        ys.observe (checkTrace linked p (target r.link r.initial.pc .encode) (encoder i j) n'
          (packet k j qt keys' sig')) ∧
      wrapperObservations (projection layout z (encoderEntry r.link r.initial s)) (block r.link (.test .encoded)) =
        wrapperObservations (projection other z' (encoderEntry d.link d.initial t)) (block d.link (.test .encoded)) := by
  have right := f.entry
  rw [← pub.encoder_eq,← pub.layout,← common.link,← common.pc] at right
  have ip : link n = link n' := by rw [x.return_pc,y.return_pc,common.pc]
  obtain ⟨xs,ys,z,z',first,second,r1,r2,ok,ok',_,events⟩ :=
    encode_pair linked p _ _ _ _ _ _ one two tick tick' n n' l.entry right ip rfl
      (pub.message.size pt qt keys keys' sig sig')
  obtain ⟨w,left⟩ := x.advance vi wi l first r1 ok
  have next := @AtEncoder.advance (r := d) (i := k) (j := j) (pt := qt) (keys := keys')
    (sig := sig') (s := t) (m := m') (n := n') (z := z') (linked := linked) (code := code)
    (p := p) (a := b)
  rw [← pub.encoder_eq,← pub.layout,← common.link,← common.pc] at next
  obtain ⟨w',after⟩ := @next two tick' ys y vk wk f second r2 ok'
  refine ⟨xs,ys,z,z',w,w',first,second,left,after,first.bounded l.entry,second.bounded right,events,?_⟩
  rw [common.link]
  have pos := left.position.trans ((congrArg (· + 458) common.pc).trans after.position.symm)
  rw [common.link] at pos
  exact Segment.public .encoded d.link pos trivial

end Discv5.OnWhoareyou.RISCV64
