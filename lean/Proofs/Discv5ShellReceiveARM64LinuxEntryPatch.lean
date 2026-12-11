import Proofs.Discv5ShellReceiveARM64LinuxClockPeer

namespace Discv5.ShellReceive.ARM64.Linux

open Arm64 Discv5.Baseline
open Discv5.ShellSockaddr.ARM64 (Within Span)
open Discv5.ShellNow.ARM64.Linux (Completion)

theorem code_apart {table socket deadline owner r peer}
    (e : Entry table socket deadline owner) (away : Peer owner peer)
    (member : r ∈ executableRegions owner) : Apart peer r.base r.size := by
  have inside := apart_region away member (e.regions r (by simp [member]))
    (off := 0) (width := r.size) (by omega)
  simpa only [BitVec.add_zero] using inside

theorem frame_apart {table socket deadline owner peer}
    (e : Entry table socket deadline owner) (away : Peer owner peer) :
    Apart peer (frame owner).base 240 := by
  have loan := write_loan e (.refl owner) (r := frame owner) (off := 0) (width := 240)
    (by simp [writableRegions]) (by change 240 ≤ 240; decide)
  simpa only [BitVec.add_zero] using away.write loan

theorem child_clock_apart {table socket deadline owner s peer}
    (e : Entry table socket deadline owner) (away : Peer owner peer)
    (base : s.pc = clockBase owner.pc) (stack : s.sp = owner.sp - 224) :
    Apart peer s.pc 68 ∧ Apart peer (Discv5.ShellNow.ARM64.Linux.buffer s) 16 := by
  constructor
  · rw [base]
    exact code_apart e away (r := clockCode owner) (by simp [executableRegions])
  · have same : Discv5.ShellNow.ARM64.Linux.buffer s = (frame owner).base := by
      unfold Discv5.ShellNow.ARM64.Linux.buffer frame
      rw [stack]
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [same]
    exact apart_prefix (frame_apart e away) (by decide)

private theorem site_apart {peer base : Address} {n : Nat} (apart : Apart peer base (4*n))
    (i : Fin n) : Apart peer (base + BitVec.ofNat 64 (4*i.val)) 4 :=
  apart_suffix apart (off := 4*i.val) (by have := i.isLt; omega)

theorem clock_entry_patch {s : State} {peer : Address} (checked : Discv5.ShellNow.ARM64.Linux.Entry s)
    (codeApart : Apart peer s.pc 68) (stackApart : Apart peer (Discv5.ShellNow.ARM64.Linux.buffer s) 16)
    (byte : BitVec 8) : Discv5.ShellNow.ARM64.Linux.Entry (patch s peer byte) := by
  refine ⟨?_, checked.running, checked.codeValid, checked.stackRoom, checked.stackAligned, ?_, ?_,
    checked.codeApart, checked.returnOutside, checked.returnAligned, ?_⟩
  · intro i
    obtain ⟨aligned, executable, word⟩ := checked.imageLoaded i
    have same := patch_image_word byte (s := s) (site_apart codeApart i)
    exact ⟨aligned, same.1.trans executable, same.2.trans word⟩
  · exact (patch_readable _ _ _ _ _ stackApart).trans checked.stackRead
  · exact (patch_allPerm _ _ _ _ _ _).trans checked.stackWrite
  · exact (patch_allPerm _ _ _ _ _ _).trans checked.returnExecutable

theorem endpoint_entry_patch {s : State} {peer : Address}
    (checked : Discv5.ShellEndpoint.ARM64.Entry .linux s)
    (codeApart : Apart peer s.pc 136) (sourceApart : Apart peer (s.readReg64 .x0) 24)
    (byte : BitVec 8) : Discv5.ShellEndpoint.ARM64.Entry .linux (patch s peer byte) := by
  refine ⟨?_, checked.running, checked.codeValid, checked.inputValid, checked.outputValid, ?_, ?_,
    checked.inputApart, checked.codeApart, checked.returnOutside, checked.returnAligned, ?_, checked.stackAligned⟩
  · intro i
    obtain ⟨aligned, executable, word⟩ := checked.imageLoaded i
    have same := patch_image_word byte (s := s) (site_apart codeApart i)
    exact ⟨aligned, same.1.trans executable, same.2.trans word⟩
  · exact (patch_readable _ _ _ _ _ sourceApart).trans checked.inputRead
  · exact (patch_allPerm _ _ _ _ _ _).trans checked.outputWrite
  · exact (patch_allPerm _ _ _ _ _ _).trans checked.returnExecutable

theorem Entry.patch {table socket deadline s peer}
    (e : Entry table socket deadline s) (away : Peer s peer) (byte : BitVec 8) :
    Entry table socket deadline (patch s peer byte) := by
  refine ⟨e.running, ?_, ?_, ?_, e.codeRoom, e.stackRoom, e.stackAligned, e.eventAligned,
    e.eventEnd, e.regions, ?_, ?_, e.outputApart, e.immutable, e.returnAligned, ?_,
    e.returnOutside, e.returnStable, e.owns, e.descriptorFits, ?_, ?_⟩
  · intro i
    obtain ⟨aligned, executable, word⟩ := e.wrapper i
    have allCode := code_apart e away (r := code s) (by simp [executableRegions])
    have span : Apart peer (pcAt s.pc i) 4 := apart_suffix allCode (off := i.val*4)
      (by change i.val*4+4 ≤ 352; have := i.isLt; omega)
    have same := patch_image_word byte (s := s) span
    exact ⟨aligned, same.1.trans executable, same.2.trans word⟩
  · intro i
    obtain ⟨aligned, executable, word⟩ := e.clock i
    have allCode := code_apart e away (r := clockCode s) (by simp [executableRegions])
    have same := patch_image_word byte (s := s) (site_apart allCode i)
    exact ⟨aligned, same.1.trans executable, same.2.trans word⟩
  · intro i
    obtain ⟨aligned, executable, word⟩ := e.endpoint i
    have allCode := code_apart e away (r := endpointCode s) (by simp [executableRegions])
    have same := patch_image_word byte (s := s) (site_apart allCode i)
    exact ⟨aligned, same.1.trans executable, same.2.trans word⟩
  · intro r member
    change r ∈ readableRegions s at member
    have scope (i : Nat) (inside : i < r.size) : r.base + BitVec.ofNat 64 i ≠ peer := by
      intro same
      apply away.1 r (by simp [member])
      rw [← same]
      exact Discv5.Bucket.ARM64.offset_in (e.regions r (by simp [member])) inside
    exact (patch_readable _ _ _ _ _ scope).trans (e.reads r member)
  · intro r member
    change r ∈ writableRegions s at member
    exact (patch_allPerm _ _ _ _ _ _).trans (e.writes r member)
  · exact (patch_allPerm _ _ _ _ _ _).trans e.returnExec
  · have read := read_loan e (.refl s) (r := context s) (off := 0) (width := 8)
      (by simp [readableRegions]) (by change 8 ≤ 64; decide)
    have same := patch_read64 s.mem peer (context s).base byte
      (by simpa only [BitVec.add_zero] using away.read read)
    exact same.trans e.storedSocket
  · have read := read_loan e (.refl s) (r := deadlineWord s) (off := 0) (width := 8)
      (by simp [readableRegions]) (by change 8 ≤ 8; decide)
    have same := patch_read64 s.mem peer (deadlineWord s).base byte
      (by simpa only [BitVec.add_zero] using away.read read)
    exact same.trans e.storedDeadline

theorem clock_segment_of_complete {base link : Address} {s t : State} {c : Completion}
    {trace : List Discv5.ShellNow.ARM64.Linux.Observation}
    (run : Discv5.ShellNow.ARM64.Linux.Returned base link c s trace t) :
    Discv5.ShellNow.ARM64.Linux.Prefix base link c s trace t := by
  induction run with
  | done => exact .empty _
  | next live inside fetch _ ih => exact .next live inside fetch ih

theorem clock_return_patch {table socket deadline owner s t peer c trace}
    (outer : Entry table socket deadline owner) (away : Peer owner peer)
    (checked : Discv5.ShellNow.ARM64.Linux.Entry s) (base : s.pc = clockBase owner.pc)
    (stack : s.sp = owner.sp - 224)
    (run : Discv5.ShellNow.ARM64.Linux.Returned s.pc (continuation s) c s trace t)
    (byte : BitVec 8) :
    Discv5.ShellNow.ARM64.Linux.Returned s.pc (continuation s) c (patch s peer byte) trace (patch t peer byte) := by
  obtain ⟨code, buffer⟩ := child_clock_apart outer away base stack
  have safe := (ARM64.Linux.discv5_shell_now.equal.memorySafety c s t trace checked run).1
  have patched := clock_segment_patch c checked (clock_segment_of_complete run) checked.imageLoaded safe code buffer byte
  exact patched.returned (ARM64.Linux.discv5_shell_now.equal.abi c s t trace checked run).1

end Discv5.ShellReceive.ARM64.Linux
