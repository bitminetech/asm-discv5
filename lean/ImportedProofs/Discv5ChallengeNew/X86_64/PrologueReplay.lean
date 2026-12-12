import ImportedProofs.Discv5ChallengeNew.X86_64.Plain
import ImportedProofs.Discv5ChallengeNew.X86_64.NativeCalls

namespace Discv5.ChallengeNew.X86_64

open X86 Crypto.Baseline Crypto.X86_64

private theorem saveAt {s v : Cpu} {sha d a} {off len n : Nat} (r : GPR)
    (entry : Entry s sha d a) (phase : WrapperPlacement (s := s) sha v off)
    (listed : off ∈ offsets) (fits : off + len ≤ extent) (site : off < extent)
    (decode : fetchAt off = some (save r len)) (positive : 1 ≤ n) (within : n ≤ 6)
    (prior : v.regs.rsp = s.regs.rsp - BitVec.ofNat 64 (8 * (n - 1))) :
    let out := step (save r len) v
    wrapperFrames s sha v out
      [atOffset s.rip off (save r len) [⟨true, s.regs.rsp - BitVec.ofNat 64 (8*n), 8⟩]] ∧
      WrapperPlacement (s := s) sha out (off + len) ∧
      out.regs.rsp = s.regs.rsp - BitVec.ofNat 64 (8 * n) := by
  have location : v.regs.rsp - 8#64 = s.regs.rsp - BitVec.ofNat 64 (8 * n) := by
    rw [prior, BitVec.sub_sub, show 8#64 = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add,
      show 8 * (n - 1) + 8 = 8 * n by omega]
  obtain ⟨path, pos⟩ := retire_save r entry phase listed fits site decode positive within location
  exact ⟨path, pos, (congrArg (fun x => x.regs.rsp) (step_save v phase.live r len)).trans location⟩

def firstSetup : List Plain := [.reserve, .move .r15 .rdi, .move .rbx .rsi]
def senderArguments : List Plain :=
  [.pointer .r13 .r15 136 7, .move .rdi .rbx, .pointer .rsi .r13 40 4, .literal .rdx 32]

private theorem save_keeps_argument (v : Cpu) (live : v.ms = none) (r : GPR) (len : Nat) :
    (step (save r len) v).regs.rdi = v.regs.rdi := by
  rw [step_save _ live]
  rfl

private theorem firstSetup_argument (v : Cpu) (live : v.ms = none) :
    (executeLinear (firstSetup.map Plain.instruction) v).regs.r15 = v.regs.rdi := by
  simp [executeLinear, firstSetup, Plain.instruction, step_reserve, step_move, live, Regs.get, Regs.set]

def prologueEvents (s : Cpu) : List Event :=
  [atOffset s.rip 0 (save .rbx 1) [⟨true, s.regs.rsp - 8#64, 8⟩],
   atOffset s.rip 1 (save .rbp 1) [⟨true, s.regs.rsp - 16#64, 8⟩],
   atOffset s.rip 2 (save .r12 2) [⟨true, s.regs.rsp - 24#64, 8⟩],
   atOffset s.rip 4 (save .r13 2) [⟨true, s.regs.rsp - 32#64, 8⟩],
   atOffset s.rip 6 (save .r14 2) [⟨true, s.regs.rsp - 40#64, 8⟩],
   atOffset s.rip 8 (save .r15 2) [⟨true, s.regs.rsp - 48#64, 8⟩]] ++
  Plain.events s.rip 10 firstSetup ++
  [atOffset s.rip 20 (loadWord .r12 .r15 8) [⟨false, rootAddress s, 8⟩]] ++
  Plain.events s.rip 24 senderArguments

set_option maxHeartbeats 5000000 in
theorem prologue_replay {s : Cpu} {sha d a} (entry : Entry s sha d a) :
    let u := executeLinear prologue s
    wrapperFrames s sha s u (prologueEvents s) ∧ WrapperPlacement (s := s) sha u 43 := by
  have initial : WrapperPlacement (s := s) sha s 0 :=
    ⟨by simp, entry.live, entry.forward, Frame.refl s⟩
  obtain ⟨r1, p1, sp1⟩ := saveAt (n := 1) .rbx entry initial
    (len := 1) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) (by simp)
  obtain ⟨r2, p2, sp2⟩ := saveAt (n := 2) .rbp entry p1
    (len := 1) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) sp1
  obtain ⟨r3, p3, sp3⟩ := saveAt (n := 3) .r12 entry p2
    (len := 2) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) sp2
  obtain ⟨r4, p4, sp4⟩ := saveAt (n := 4) .r13 entry p3
    (len := 2) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) sp3
  obtain ⟨r5, p5, sp5⟩ := saveAt (n := 5) .r14 entry p4
    (len := 2) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) sp4
  obtain ⟨r6, p6, _⟩ := saveAt (n := 6) .r15 entry p5
    (len := 2) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide) (by decide) sp5
  obtain ⟨setup, placed⟩ := Plain.precise_block entry firstSetup p6 (by decide +kernel)
  let u := step (save .r15 2) (step (save .r14 2) (step (save .r13 2)
    (step (save .r12 2) (step (save .rbp 1) (step (save .rbx 1) s)))))
  have argument : (executeLinear (firstSetup.map Plain.instruction) u).regs.r15 = scratch s := by
    refine (firstSetup_argument u p6.live).trans ?_
    dsimp only [u]
    rw [save_keeps_argument _ p5.live, save_keeps_argument _ p4.live,
      save_keeps_argument _ p3.live, save_keeps_argument _ p2.live,
      save_keeps_argument _ p1.live, save_keeps_argument _ initial.live]
    rfl
  obtain ⟨getRoot, withRoot⟩ := retire_load_root entry placed argument
  obtain ⟨args, final⟩ := Plain.precise_block entry senderArguments withRoot (by decide +kernel)
  exact ⟨((((((((r1.append r2).append r3).append r4).append r5).append r6).append setup).append getRoot).append args), final⟩

set_option maxHeartbeats 1000000 in
theorem prologue_call {s : Cpu} {sha d a} (entry : Entry s sha d a) :
    let before := executeLinear prologue s
    let u := enterChild before (copyBase s.rip)
    wrapperFrames s sha s before (prologueEvents s) ∧
      wrapperFrames s sha before u ((Child.copy .sender).events s) ∧ CopyCall .sender s u := by
  obtain ⟨replay, placed⟩ := prologue_replay entry
  have args := (prologue_state s entry.live).2.2.2.2.2.2.2.2.2
  have thisArgs : (Child.copy .sender).Arguments s (executeLinear prologue s) :=
    ⟨args.2.1, by simpa [CopySite.destination, CopySite.offset, part, writtenSlot] using args.1,
      congrArg BitVec.toNat args.2.2⟩
  obtain ⟨retired, grant, call⟩ := Child.boundary (.copy .sender) entry placed
    (prologue_state s entry.live).2.2.2.1 thisArgs
  exact ⟨replay, ⟨retired, grant⟩, call⟩

end Discv5.ChallengeNew.X86_64
