import ImportedProofs.Discv5SendWhoareyouX86_64.MaskReady

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline Crypto.X86_64 Crypto.AES128CTR.X86_64
open Crypto.HMACSHA256 (EncodedByteList)
open Discv5.Copy.X86_64 (readBytes)

structure HeaderPrefix (p : Program) (s : Cpu) (scope : BorrowScope) (env : Environment scope)
    (tick : Nat) (challenge : Challenge) where
  copied : CopyStage p scope env (tick + (scalarEvents Fragment.header.instructions s).length)
    .copyHeader (Fragment.header.run s)
  saved : SavedArguments s copied.result
  forward : copied.result.flags.df = false
  encoded : EncodedByteList (byteView copied.result.mem) (inputBuffer s).base (headerList challenge)
  capacity : copied.result.mem.readSize .q (maskBuffer s).base = 72#64
  shared : ∀ x, scope.shared x → copied.result.mem.read x = s.mem.read x
  header : Retires p.base p.words s (scalarEvents Fragment.header.instructions s) (Fragment.header.run s)
  scheduled : ∀ m, KeepsBorrowed scope s.mem.read m.read →
    ∃ postHeader postCall postCopy,
      Scheduled p.base p.words env tick {s with mem := m} (scalarEvents Fragment.header.instructions s)
        {Fragment.header.run s with mem := postHeader} ∧
      Scheduled p.base p.words env (tick + (scalarEvents Fragment.header.instructions s).length)
        {Fragment.header.run s with mem := postHeader}
        [CallEvent .copyHeader p.base p.copy p.ctr p.send (Fragment.header.run s)]
        {called (Fragment.header.run s) p.copy with mem := postCall} ∧
      CopySchedule.Scheduled p.copy (Callee.copyHeader.resume p.base) env
        (tick + (scalarEvents Fragment.header.instructions s).length + 1)
        {called (Fragment.header.run s) p.copy with mem := postCall} copied.observations
        {copied.result with mem := postCopy} ∧
      KeepsBorrowed scope copied.result.mem.read postCopy.read

theorem Entry.header_prefix {p : Program} {a : Authority} {actual : Nat} {s : Cpu}
    {challenge : Challenge} (entry : Entry p a actual s challenge)
    (env : Environment (p.scope s actual)) (tick : Nat) :
    Nonempty (HeaderPrefix p s (p.scope s actual) env tick challenge) := by
  have atHeader : s.rip = p.base + BitVec.ofNat 64 Fragment.header.sites.head! := by
    simpa only [show BitVec.ofNat 64 Fragment.header.sites.head! = 0#64 from rfl, BitVec.add_zero] using entry.pc
  obtain ⟨serial, _, unchanged, schedule⟩ := fragment_schedule (Location.header (original := s))
    atHeader entry.running entry.stack entry.scratch entry.ownCode entry.relocations entry.images.caller
    entry.codeImmutable env tick
  have images := entry.images_of_frame entry.images (fun x hit => unchanged x (entry.noAlias x hit))
  obtain ⟨live, site, _, _, _, _, _, _, _, _⟩ := header_arguments s entry.running
  have atCall : (Fragment.header.run s).rip = p.base + BitVec.ofNat 64 Callee.copyHeader.site := by
    rw [site, entry.pc]
    rfl
  obtain ⟨saved, layout⟩ := header_call s entry.running p.copy
  have ready := entry.call_ready images .copyHeader live atCall
  obtain ⟨stage⟩ := entry.copy_stage (Or.inl rfl) ready layout images
    ((header_df s entry.running).trans entry.forward) saved.sp env
    (tick + (scalarEvents Fragment.header.instructions s).length)
  have safe (x) (hit : (p.scope s actual).shared x) :
      stage.result.mem.read x = s.mem.read x := by
    have block := entry.noAlias x hit
    obtain ⟨_, _, _, _, fits⟩ :=
      copy_geometries s (Or.inl rfl : CopyBranch .copyHeader) entry.scratch entry.challenge.valid entry.slotScratch
    have stack : ¬(Crypto.HMACSHA256.regionSlice (privateStack s) 1424 8).Contains x := fun h =>
      block (.inl (Crypto.HMACSHA256.regionSlice_inside _ _ _ (private_stack_valid entry.stack)
        (by change 1432 ≤ 1488; decide) x h))
    have target : ¬(copyTarget s .copyHeader).Contains x := fun h => block (.inr (.inl (fits x h)))
    exact (entry.copy_frame stage layout saved.sp x stack target).trans (unchanged x block)
  obtain ⟨encoded, cap⟩ := entry.header_encoded stage layout saved.sp unchanged
  refine ⟨⟨stage, saved.copy stage.stack stage.kept,
    stage.forward.trans ((header_df s entry.running).trans entry.forward), encoded, cap, safe, serial, ?_⟩⟩
  intro m held
  obtain ⟨postHeader, first, heldHeader⟩ := schedule m held
  obtain ⟨postCall, postCopy, call, path, finalHeld⟩ := stage.scheduled postHeader heldHeader
  exact ⟨postHeader, postCall, postCopy, first, call, path, finalHeld⟩

end Discv5.SendWhoareyou.X86_64
