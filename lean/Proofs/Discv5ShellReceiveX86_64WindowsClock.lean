import Proofs.Discv5ShellReceiveX86_64WindowsPrologue
import Proofs.Discv5ShellNowX86_64WindowsPreserved

namespace Discv5.ShellReceive.X86_64.Windows

open X86 Discv5.Baseline
open Discv5.Bucket.X86_64 (offset_in read_word_unchanged)

set_option maxRecDepth 4096

def ClockReturn (owner : Cpu) (a : Val) : Prop :=
  a = owner.rip + 0x1f ∨ a = owner.rip + 0x109

theorem clock_entry {g api table socket deadline owner child}
    (e : Entry g api table socket deadline owner) (stable : Frame owner child)
    (live : child.ms = none) (pc : child.rip = clockPC owner.rip)
    (rsp : child.regs.rsp = localBase owner - 8#64)
    (link : ClockReturn owner (resume child)) : Discv5.ShellNow.X86_64.Windows.Entry g api.clock child := by
  let text := Discv5.ShellNow.X86_64.Windows.text (clockPC owner.rip)
  let thunk := Discv5.ShellNow.X86_64.Windows.importCode (clockPC owner.rip)
  let iat := Discv5.ShellNow.X86_64.Windows.importSlot (clockPC owner.rip)
  let wrapper : Region := ⟨owner.rip, body.length⟩
  have textLinked : text ∈ linkedCode owner := by simp [text, linkedCode]
  have thunkLinked : thunk ∈ linkedCode owner := by simp [thunk, linkedCode]
  have iatStable : iat ∈ stableData owner := by simp [iat, stableData]
  have stackWrite : stack owner ∈ ownerWrites owner := by simp [ownerWrites]
  have wrapperLinked : wrapper ∈ linkedCode owner := by simp [wrapper, linkedCode, codeRegions]
  have tv := e.regionsValid text (by simp [textLinked])
  have iv := e.regionsValid thunk (by simp [thunkLinked])
  have sv := e.regionsValid iat (by simp [iatStable])
  have wv := e.regionsValid wrapper (by simp [wrapperLinked])
  have spNat : child.regs.rsp.toNat = owner.regs.rsp.toNat - 256 := by
    rw [rsp, localBase, BitVec.sub_sub]
    change (owner.regs.rsp - 256#64).toNat = _
    exact BitVec.toNat_sub_of_le (by
      change 256 ≤ owner.regs.rsp.toNat
      have := e.stackRoom
      omega)
  have frameBase : (Discv5.ShellNow.X86_64.Windows.frame child.regs.rsp).base = (stack owner).base := by
    change child.regs.rsp - 48#64 = owner.regs.rsp - 304#64
    rw [rsp, localBase, BitVec.sub_sub, BitVec.sub_sub]
    change owner.regs.rsp - (248#64 + (8#64 + 48#64)) = _
    rfl
  have stackNat : (stack owner).base.toNat = owner.regs.rsp.toNat - 304 :=
    BitVec.toNat_sub_of_le e.stackRoom
  have frameIn (a : Val) (h : (Discv5.ShellNow.X86_64.Windows.frame child.regs.rsp).Contains a) :
      (stack owner).Contains a := by
    change (Discv5.ShellNow.X86_64.Windows.frame child.regs.rsp).base.toNat ≤ a.toNat ∧
      a.toNat < (Discv5.ShellNow.X86_64.Windows.frame child.regs.rsp).base.toNat + 48 at h
    rw [frameBase] at h
    change (stack owner).base.toNat ≤ a.toNat ∧ a.toNat < (stack owner).base.toNat + 304
    omega
  have returnIn (a : Val) (h : (Discv5.ShellNow.X86_64.Windows.returnSlot child.regs.rsp).Contains a) :
      (stack owner).Contains a := by
    change child.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < child.regs.rsp.toNat + 8 at h
    change (stack owner).base.toNat ≤ a.toNat ∧ a.toNat < (stack owner).base.toNat + 304
    rw [spNat] at h
    rw [stackNat]
    have := e.stackRoom
    omega
  have resumeMember : wrapper.Contains (resume child) := by
    rcases link with h | h <;> rw [h]
    · exact offset_in wv (i := 0x1f) (by change 0x1f < body.length; decide)
    · exact offset_in wv (i := 0x109) (by change 0x109 < body.length; decide)
  have resumeCode := e.execute wrapper wrapperLinked _ resumeMember
  have codeContainsOffset (r : Region) (a : Val) (h : r.Contains a) :
      ∃ j < r.size, a = r.base + BitVec.ofNat 64 j := by
    change r.base.toNat ≤ a.toNat ∧ a.toNat < r.base.toNat + r.size at h
    refine ⟨a.toNat - r.base.toNat, by omega, ?_⟩
    apply BitVec.eq_of_toNat_eq
    have delta : a.toNat - r.base.toNat < 2^64 := by have := a.isLt; omega
    have eq : r.base.toNat + (a.toNat - r.base.toNat) = a.toNat := by omega
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt delta, eq, Nat.mod_eq_of_lt a.isLt]
  have cancel (a b : Val) (h : owner.rip + a = owner.rip + b) : a = b := by
    have same := congrArg (fun x => -owner.rip + x) h
    simpa only [← BitVec.add_assoc, BitVec.add_left_neg, BitVec.zero_add] using same
  have retOutside : ¬text.Contains (resume child) ∧ ¬thunk.Contains (resume child) := by
    constructor
    · intro hit
      have clockNat : (clockPC owner.rip).toNat = owner.rip.toNat - 0x340 :=
        BitVec.toNat_sub_of_le (by change 0x340 ≤ owner.rip.toNat; have := e.codeRoom; omega)
      have near := hit.2
      change (resume child).toNat < (clockPC owner.rip).toNat + Discv5.ShellNow.X86_64.Windows.image.length at near
      rw [clockNat] at near
      have high : owner.rip.toNat ≤ (resume child).toNat := resumeMember.1
      have room := e.codeRoom
      have width : Discv5.ShellNow.X86_64.Windows.image.length < 0x340 := by decide
      omega
    · intro hit
      obtain ⟨j, fit, addr⟩ := codeContainsOffset thunk _ hit
      change j < Discv5.ShellNow.X86_64.Windows.importImage.length at fit
      have width : Discv5.ShellNow.X86_64.Windows.importImage.length = 6 := by decide
      change resume child = (owner.rip - 0x340#64 + 0xfc0#64) + BitVec.ofNat 64 j at addr
      have base : owner.rip - 0x340#64 + 0xfc0#64 + BitVec.ofNat 64 j =
          owner.rip + (0xc80#64 + BitVec.ofNat 64 j) := by
        simp only [BitVec.sub_eq_add_neg]
        rw [BitVec.add_assoc owner.rip (-0x340#64) 0xfc0#64, BitVec.add_assoc]
        rfl
      rw [base] at addr
      have jNat : (BitVec.ofNat 64 j).toNat = j := by
        simp only [BitVec.toNat_ofNat]
        exact Nat.mod_eq_of_lt (by omega)
      rcases link with h | h <;> rw [h] at addr <;>
        have natSame := congrArg BitVec.toNat (cancel _ _ addr) <;>
        rw [BitVec.toNat_add, jNat, show (0xc80#64).toNat = 0xc80 from rfl,
          Nat.mod_eq_of_lt (by omega)] at natSame
      · change 0x1f = 0xc80 + j at natSame
        omega
      · change 0x109 = 0xc80 + j at natSame
        omega
  have thunkAt : thunk.Contains thunk.base := by
    have atStart := offset_in iv (i := 0) (by change 0 < Discv5.ShellNow.X86_64.Windows.importImage.length; decide)
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using atStart
  have aApi : api.clock ∈ [api.clock, api.poll, api.receive, api.error, resume owner] := by simp
  have apiApart := (e.apiApart api.clock (by simp)).2
  have apiReturn : api.clock ≠ resume child := fun h =>
    apiApart wrapper (by simp [wrapperLinked]) (h ▸ resumeMember)
  have stackExec (a : Val) (inside : (Discv5.ShellNow.X86_64.Windows.returnSlot child.regs.rsp).Contains a) :
      g.readable a ∧ canonical a = true := e.reads _ (by simp) _ (returnIn a inside)
  have childResumeSp : canonical (child.regs.rsp + 8) = true := by
    have addr : child.regs.rsp + 8 = (stack owner).base + BitVec.ofNat 64 56 := by
      change child.regs.rsp + 8#64 = (stack owner).base + 56#64
      rw [rsp, BitVec.sub_add_cancel]
      change owner.regs.rsp - 248#64 = owner.regs.rsp - 304#64 + 56#64
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
      rfl
    rw [addr]
    exact (e.writes _ stackWrite _ (stack_offset e (by decide))).2
  refine ⟨?_, ?_, live, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    e.apiCode _ aApi, ?_, childResumeSp, ⟨resumeCode.2, resumeCode.1⟩, ?_, ?_⟩
  · rw [pc]
    exact stable_loaded e stable textLinked e.clockLoaded
  · rw [pc]
    exact stable_loaded e stable thunkLinked e.clockThunkLoaded
  · rw [spNat]
    have := e.stackAlignment
    have := e.stackRoom
    omega
  · have := e.stackRoom
    omega
  · rw [pc]
    exact tv
  · rw [pc]
    exact iv
  · rw [pc]
    exact sv
  · change (Discv5.ShellNow.X86_64.Windows.frame child.regs.rsp).base.toNat + 48 ≤ 2^64
    rw [frameBase, stackNat]
    have := owner.regs.rsp.isLt
    omega
  · change child.regs.rsp.toNat + 8 ≤ 2^64
    rw [spNat]
    have := owner.regs.rsp.isLt
    omega
  · rw [pc, ← e.clockIAT]
    apply read_word_unchanged
    intro j fit
    exact stable _ (fun output allowed => e.immutable iat (by simp [iatStable]) output allowed _
      (offset_in sv fit))
  · intro a hit
    have inStack := frameIn a hit
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [pc]
      exact fun h => e.immutable text (by simp [textLinked]) _ stackWrite _ h inStack
    · rw [pc]
      exact fun h => e.immutable thunk (by simp [thunkLinked]) _ stackWrite _ h inStack
    · rw [pc]
      exact fun h => e.immutable iat (by simp [iatStable]) _ stackWrite _ h inStack
    · change ¬(child.regs.rsp.toNat ≤ a.toNat ∧ a.toNat < child.regs.rsp.toNat + 8)
      change (Discv5.ShellNow.X86_64.Windows.frame child.regs.rsp).base.toNat ≤ a.toNat ∧
        a.toNat < (Discv5.ShellNow.X86_64.Windows.frame child.regs.rsp).base.toNat + 48 at hit
      rw [frameBase, stackNat] at hit
      rw [spNat]
      have := e.stackRoom
      omega
  · rw [pc]
    intro a h
    exact h.elim (e.execute text textLinked a) (e.execute thunk thunkLinked a)
  · unfold Discv5.ShellNow.X86_64.Windows.readableRegion
    rw [pc]
    rintro a (h | h | h)
    · exact e.reads _ (by simp) _ (frameIn a h)
    · exact stackExec a h
    · exact e.reads iat (by simp [iatStable]) _ h
  · exact fun a h => e.writes _ stackWrite _ (frameIn a h)
  · rw [pc]
    exact (e.execute thunk thunkLinked _ thunkAt).2
  · rw [pc]
    exact ⟨apiApart text (by simp [textLinked]), apiApart thunk (by simp [thunkLinked]), apiReturn⟩
  · rw [pc]
    exact retOutside

theorem clock_child {g api table socket deadline owner child}
    (entry : Entry g api table socket deadline owner) (stable : Frame owner child)
    (live : child.ms = none) (pc : child.rip = clockPC owner.rip)
    (rsp : child.regs.rsp = localBase owner - 8#64) (link : ClockReturn owner (resume child))
    (completion : Discv5.ShellNow.X86_64.Windows.Completion) :
    let next := Discv5.ShellNow.X86_64.Windows.finished api.clock completion child
    let trace := (Discv5.ShellNow.X86_64.Windows.runTrace api.clock completion child).map Trace.clock
    Replay g api owner socket child none trace [.clock completion] next none ∧
      Discv5.ShellNow.X86_64.Windows.Preserved child next ∧
      Frame owner next ∧ next.regs.rax = completion.value / 10000 := by
  have checked := clock_entry entry stable live pc rsp link
  obtain ⟨finish, _⟩ := Discv5.ShellNow.X86_64.Windows.run_finished checked completion
  refine ⟨.clock completion pc link rsp checked finish (.done _ _),
    Discv5.ShellNow.X86_64.Windows.canonical_preserved checked completion, ?_,
    Discv5.ShellNow.X86_64.Windows.finished_value checked completion⟩
  intro a outside
  have stackWrite : stack owner ∈ ownerWrites owner := by simp [ownerWrites]
  have base : (Discv5.ShellNow.X86_64.Windows.frame child.regs.rsp).base = (stack owner).base := by
    change child.regs.rsp - 48#64 = owner.regs.rsp - 304#64
    rw [rsp, localBase, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have childOutside : ¬(Discv5.ShellNow.X86_64.Windows.frame child.regs.rsp).Contains a := by
    intro touched
    apply outside _ stackWrite
    change (Discv5.ShellNow.X86_64.Windows.frame child.regs.rsp).base.toNat ≤ a.toNat ∧
      a.toNat < (Discv5.ShellNow.X86_64.Windows.frame child.regs.rsp).base.toNat + 48 at touched
    rw [base] at touched
    change (stack owner).base.toNat ≤ a.toNat ∧ a.toNat < (stack owner).base.toNat + 304
    omega
  rw [Discv5.ShellNow.X86_64.Windows.canonical_frame checked completion a childOutside]
  exact stable a outside

theorem first_clock {g api table socket deadline owner}
    (entry : Entry g api table socket deadline owner)
    (completion : Discv5.ShellNow.X86_64.Windows.Completion) :
    ∃ trace next, Replay g api owner socket owner none trace [.clock completion] next none ∧
      next.rip = owner.rip + 0x1f ∧ next.regs.rsp = localBase owner ∧
      next.regs.rax = completion.value / 10000 := by
  let s := preparedState owner 4
  let child := firstClockState owner s
  obtain ⟨prologue, live, pc, rsp, _, _, _, stable, _⟩ := reaches_first_clock_call entry
  obtain ⟨call, childLive, childPC, childSP, link, childFrame⟩ := first_clock_call_replay entry stable live pc rsp
  obtain ⟨clock, preserved, _, value⟩ := clock_child entry childFrame childLive childPC childSP (.inl link) completion
  refine ⟨_, _, (prologue.append call).append clock, preserved.2.1.trans link, ?_, value⟩
  rw [preserved.2.2.1, childSP]
  exact BitVec.sub_add_cancel _ _

end Discv5.ShellReceive.X86_64.Windows
