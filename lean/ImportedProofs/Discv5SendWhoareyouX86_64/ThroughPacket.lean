import ImportedProofs.Discv5SendWhoareyouX86_64.ThroughMask

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64
open Discv5.Copy.X86_64 (readBytes)
open Discv5.Reseed.X86_64 (read_word_congr)

def CopyTail.nextTick {p : Program} {s current : Cpu} {scope : BorrowScope} {env : Environment scope}
    {tick : Nat} {fragment : Fragment} {branch : Callee}
    (run : CopyTail p s current scope env tick fragment branch) : Nat :=
  tick + (scalarEvents fragment.instructions current).length + 1 + run.copy.observations.length

structure ThroughPacket (p : Program) (s current : Cpu) (scope : BorrowScope) (env : Environment scope)
    (tick : Nat) (challenge : Challenge) where
  iv : CopyTail p s current scope env tick .iv .copyIV
  masked : CopyTail p s iv.copy.result scope env iv.nextTick .masked .copyMasked
  count : masked.copy.result.mem.readSize .q (s.regs.rdi + 6792#64) = 63#64
  wire : readBytes masked.copy.result.mem (s.regs.rdi + 6800#64) 63 =
    challenge.wireBytes.data.toList.map UInt8.toBitVec
  spills : Spills s masked.copy.result.mem
  platform : PlatformEffects current masked.copy.result
  frame : ∀ x, ¬preSendWrites s x → masked.copy.result.mem.read x = current.mem.read x
  scheduled : ∀ m, KeepsBorrowed scope current.mem.read m.read →
    ∃ postIV postIVCall postIVCopy postMasked postMaskedCall postMaskedCopy,
      Scheduled p.base p.words env tick {current with mem := m}
        (scalarEvents Fragment.iv.instructions current) {Fragment.iv.run current with mem := postIV} ∧
      Scheduled p.base p.words env (tick + (scalarEvents Fragment.iv.instructions current).length)
        {Fragment.iv.run current with mem := postIV}
        [CallEvent .copyIV p.base p.copy p.ctr p.send (Fragment.iv.run current)]
        {called (Fragment.iv.run current) p.copy with mem := postIVCall} ∧
      CopySchedule.Scheduled p.copy (Callee.copyIV.resume p.base) env
        (tick + (scalarEvents Fragment.iv.instructions current).length + 1)
        {called (Fragment.iv.run current) p.copy with mem := postIVCall} iv.copy.observations
        {iv.copy.result with mem := postIVCopy} ∧
      Scheduled p.base p.words env iv.nextTick {iv.copy.result with mem := postIVCopy}
        (scalarEvents Fragment.masked.instructions iv.copy.result)
        {Fragment.masked.run iv.copy.result with mem := postMasked} ∧
      Scheduled p.base p.words env (iv.nextTick + (scalarEvents Fragment.masked.instructions iv.copy.result).length)
        {Fragment.masked.run iv.copy.result with mem := postMasked}
        [CallEvent .copyMasked p.base p.copy p.ctr p.send (Fragment.masked.run iv.copy.result)]
        {called (Fragment.masked.run iv.copy.result) p.copy with mem := postMaskedCall} ∧
      CopySchedule.Scheduled p.copy (Callee.copyMasked.resume p.base) env
        (iv.nextTick + (scalarEvents Fragment.masked.instructions iv.copy.result).length + 1)
        {called (Fragment.masked.run iv.copy.result) p.copy with mem := postMaskedCall} masked.copy.observations
        {masked.copy.result with mem := postMaskedCopy} ∧
      KeepsBorrowed scope masked.copy.result.mem.read postMaskedCopy.read

theorem Entry.through_packet {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    {env : Environment (p.scope s actual)} {tick : Nat}
    (mask : ThroughMask p s (p.scope s actual) env tick challenge) :
    Nonempty (ThroughPacket p s mask.result (p.scope s actual) env mask.nextTick challenge) := by
  obtain ⟨iv⟩ := entry.iv_tail env mask.nextTick mask.images mask.saved mask.live mask.forward mask.ret
  obtain ⟨masked⟩ := entry.masked_tail env iv.nextTick iv.copy.resident iv.saved iv.copy.live
    iv.forward iv.copy.resume iv.iv_append
  have ivBytes := entry.iv_bytes iv mask.saved mask.live
    (fun x hit => mask.shared x (.inr (.inr (.inr (.inr (.inr (.inl hit)))))))
  have maskedBytes : readBytes iv.copy.result.mem (s.regs.rdi + 11120#64) 47 =
      challenge.maskedHeader.data.toList.map UInt8.toBitVec := by
    have raw := readBytes_masked mask.result.mem (maskBuffer s).base challenge mask.encoded
    change readBytes mask.result.mem (s.regs.rdi + 11096#64 + 24#64) 47 = _ at raw
    rw [BitVec.add_assoc, show 11096#64 + 24#64 = 11120#64 from rfl] at raw
    rw [← raw]
    exact readBytes_congr_range _ _ _ _ (entry.iv_scratch_frame iv mask.saved mask.live 11120 47
      (by decide) (.inr (by decide)))
  have wire := entry.masked_wire masked iv.saved iv.copy.live ivBytes maskedBytes
  have count : masked.copy.result.mem.readSize .q (s.regs.rdi + 6792#64) = 63#64 := by
    rw [← entry.iv_count iv mask.saved mask.live]
    exact read_word_congr _ _ _ (entry.masked_scratch_frame masked iv.saved iv.copy.live 6792 8
      (by decide) (.inl (by decide)))
  have spills := entry.masked_spills masked iv.saved iv.copy.live (entry.iv_spills iv mask.saved mask.live mask.spills)
  have frame (x : Val) (outside : ¬preSendWrites s x) :
      masked.copy.result.mem.read x = mask.result.mem.read x :=
    (entry.masked_preSend_frame masked iv.saved iv.copy.live x outside).trans
      (entry.iv_preSend_frame iv mask.saved mask.live x outside)
  have platform := ((Fragment.platform .iv mask.result mask.live (by intro h; contradiction)).chain
    iv.copy.platform).chain ((Fragment.platform .masked iv.copy.result iv.copy.live (by intro h; contradiction)).chain
    masked.copy.platform)
  refine ⟨⟨iv, masked, count, wire, spills, platform, frame, ?_⟩⟩
  intro m held
  obtain ⟨postIV, postIVCall, postIVCopy, first, second, third, ivHeld⟩ := iv.scheduled m held
  obtain ⟨postMasked, postMaskedCall, postMaskedCopy, fourth, fifth, sixth, maskedHeld⟩ :=
    masked.scheduled postIVCopy ivHeld
  exact ⟨postIV, postIVCall, postIVCopy, postMasked, postMaskedCall, postMaskedCopy, first, second, third,
    fourth, fifth, sixth, maskedHeld⟩

end Discv5.SendWhoareyou.X86_64
