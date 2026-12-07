import Proofs.Discv5MsgFinishX86_64Run

namespace Discv5.MsgFinish.X86_64

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in spillAddress read_word_unchanged)

set_option maxRecDepth 14000

private theorem head_public {a b m n : Cpu} (pin : SamePublic a b)
    (left : HeaderReady a m) (right : HeaderReady b n) :
    RLPHeader.X86_64.SamePublic (headerInput a m) (headerInput b n) := by
  have dst := congrArg (· + BitVec.ofNat 64 messageOffset) pin.scratch
  have addr : headerAddress a = headerAddress b := by
    change destination a + 25#64 = destination b + 25#64
    rw [show destination a = destination b from dst]
  have ls : (headerInput a m).regs.rsp = spillAddress a 8 := child_stack left.sp
  have rs : (headerInput b n).regs.rsp = spillAddress b 8 := child_stack right.sp
  refine ⟨congrArg headerTarget pin.rip, left.dst.trans (addr.trans right.dst.symm),
    left.len.trans (pin.length.trans right.len.symm), left.tag.trans right.tag.symm, ?_, ?_⟩
  · rw [ls, rs, spillAddress, spillAddress, pin.sp]
  · exact (child_link left.sp).trans ((congrArg (sitePC · 21) pin.rip).trans (child_link right.sp).symm)

theorem public_trace (head : CheckedHeader)
    {g h : Authority} {a b af bf : Cpu} {x y : List Access}
    (pin : SamePublic a b) (left : Execution g a af x) (right : Execution h b bf y) : x = y := by
  obtain ⟨m, mf, xm, lm, gm, dm, rfl⟩ := left.headerRun
  obtain ⟨n, nf, yn, rn, gn, dn, rfl⟩ := right.headerRun
  have child := (head.publicTrace g h (headerInput a m) (headerInput b n) mf nf xm yn
    gm gn (head_public pin lm rn) dm dn)
  have dst : destination a = destination b := congrArg (· + BitVec.ofNat 64 messageOffset) pin.scratch
  have src : source a = source b := congrArg (· + BitVec.ofNat 64 payloadOffset) pin.scratch
  simp only [fullTrace, prepareTrace, prologueTrace, prologueEvent, callEvent, copyTrace, payloadStart,
    countTrace, restoreTrace, headerAddress, typeAddress, spillAddress, pin.rip, pin.sp, pin.length,
    dst, src, child]

theorem output_public {a b : Cpu} (pin : SamePublic a b)
    (tag : (kind a).truncate 8 = (kind b).truncate 8) (bodyBytes : payload a = payload b) :
    destination a = destination b ∧ (output a).size = (output b).size ∧ encoded a = encoded b := by
  refine ⟨congrArg (· + BitVec.ofNat 64 messageOffset) pin.scratch, ?_, ?_⟩
  · simp only [output, pin.length]
  · unfold encoded reference body
    rw [tag, bodyBytes]

private theorem applies_outside (m : Mem) (changes : List (Address × BitVec 8)) (p : Address)
    (apart : ∀ w ∈ changes, p ≠ w.1) : (applyWrites m changes).read p = m.read p := by
  induction changes generalizing m with
  | nil => rfl
  | cons pair tail ih =>
    change (applyWrites (m.write pair.1 pair.2) tail).read p = m.read p
    rw [ih _ (fun w h => apart w (List.mem_cons_of_mem _ h))]
    exact Mem.read_write_ne _ _ _ _ (apart pair List.mem_cons_self)

theorem peer_input {g : Authority} {s : Cpu} (entry : Entry g s)
    {changes : List (Address × BitVec 8)} (peer : PeerWrites s changes) :
    let u := {s with mem := applyWrites s.mem changes}
    SamePublic s u ∧ (kind s).truncate 8 = (kind u).truncate 8 ∧ payload s = payload u := by
  let u := {s with mem := applyWrites s.mem changes}
  refine ⟨⟨rfl, rfl, rfl, rfl, ?_⟩, rfl, ?_⟩
  · unfold continuation
    symm
    apply read_word_unchanged
    intro j hj
    have point := offset_in entry.returnSlotValid (show j < (returnSlot s).size from hj)
    exact (applies_outside _ _ _ (fun w h eq => peer w h (.inr (.inr (.inr (.inr (eq ▸ point)))))))
  · unfold payload
    apply readBytes_eq
    intro j hj
    have point := offset_in (input_valid entry) hj
    exact (applies_outside _ _ _ (fun w h eq => peer w h (.inr (.inl (eq ▸ point))))).symm

end Discv5.MsgFinish.X86_64
