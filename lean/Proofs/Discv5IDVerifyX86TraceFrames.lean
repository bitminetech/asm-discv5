import Proofs.Discv5IDVerifyX86Trace

namespace Discv5.IDVerify.X86_64

open X86
open Crypto.Baseline (Authority BorrowScope CallAccess)
open Crypto.X86_64 (Environment Event MemoryEffect)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Discv5.Copy.X86_64 (Observation fetch observe instructions decode_member loadCounter setResult ret
  copyBytes iteration iterationExit)

theorem linked_schedule_frame {Image : Type} {family : Family Image}
    {a : Authority} {outer : BorrowScope} {env : Environment outer} {tick : Nat}
    {s t : Cpu} {events : List Event}
    (run : LinkedSchedule family a env tick s events t)
    (safety : ∀ e ∈ events, Discv5.Hash.X86_64.AllowedEvent outer e)
    (p : Val) (held : outer.protected p) (readonly : ¬outer.exclusive p) :
    t.mem.read p = s.mem.read p := by
  induction run with
  | nil => rfl
  | @step step start finish r op trace data live _ shape observed _ _ ih =>
    let actual := {start with mem := env.memory step start}
    have actualLive : actual.ms = none := live
    have actualObserved : family.observes r actual op = some data :=
      (family.observes_overlay r start _ op).trans observed
    obtain ⟨effect, touch, memory, _⟩ := family.memory_effect shape actual actual.mem data actualLive
      actualObserved (fun _ _ => rfl)
    have separate : ¬effect.touches p := by
      intro written
      exact readonly ((safety _ List.mem_cons_self).2.1 p (touch p written))
    exact (ih fun e he => safety e (List.mem_cons_of_mem _ he)).trans ((congrArg (fun m : Mem => m.read p) memory).trans
      ((effect.frame _ _ separate).trans (env.keeps step start p held)))

private theorem copy_step_frame {s : Cpu} {op : Instr}
    (member : op ∈ instructions) (live : s.ms = none) (p : Val)
    (outside : (observe s op).write ≠ some p) : (step op s).mem.read p = s.mem.read p := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · rw [loadCounter, step_mov_reg_reg .q .rcx .rdx live]
  · by_cases zero : s.regs.rcx = 0#64
    · rw [iterationExit _ live zero]
    have apart : p ≠ s.regs.rdi := by
      intro equal
      exact outside (by simp [observe, copyBytes, zero, equal])
    cases forward : s.flags.df with
    | false =>
      rw [iteration _ live forward zero]
      exact Mem.read_write_ne _ _ _ _ apart
    | true =>
      have backward : step copyBytes s =
          {s with
            regs := {s.regs with rcx := s.regs.rcx - 1, rdi := s.regs.rdi - 1, rsi := s.regs.rsi - 1}
            mem := s.mem.write s.regs.rdi (s.mem.read s.regs.rsi)} := by
        simp [copyBytes, step, Cpu.stopped, live, Op.lockIllegal, show repApplies .rep .movs = true from rfl, RepPrefix.terminates,
          Regs.get, Regs.set, Cpu.readMem, Cpu.setReg, Cpu.setRip, Cpu.writeMem,
          stringIter, Value.writeView, Size.bytes, Mem.readSize, Mem.readN, Mem.writeSize, Mem.writeN,
          forward, zero, BitVec.sub_eq_add_neg]
      rw [backward]
      exact Mem.read_write_ne _ _ _ _ apart
  · rw [setResult, step_mov_reg_reg .q .rax .rdi live]
  · by_cases allowed : canonical (s.mem.readSize .q s.regs.rsp) = true
    · rw [ret, step_ret_taken live allowed]
      rfl
    · have bad : canonical (s.mem.readSize .q s.regs.rsp) = false := by simpa using allowed
      simp [ret, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readMem, Regs.get, bad, Cpu.halt]

theorem CopySchedule.keeps_protected {outer : BorrowScope} {env : Environment outer} {base stop : Val}
    {tick : Nat} {s t : Cpu} {events : List Observation}
    (run : CopySchedule env base stop tick s events t) (safe : ∀ e ∈ events, CopyAccess outer e)
    (p : Val) (held : outer.protected p) (readonly : ¬outer.exclusive p) :
    t.mem.read p = s.mem.read p := by
  induction run with
  | done => rfl
  | @next step start finish op trace live _ decoded _ ih =>
    let actual := {start with mem := env.memory step start}
    have code : op ∈ instructions := by
      unfold fetch at decoded
      dsimp only at decoded
      split at decoded
      · exact decode_member decoded
      · contradiction
    have noWrite : (observe actual op).write ≠ some p :=
      fun equal => readonly ((safe _ List.mem_cons_self).2.2 p equal)
    exact (ih fun e he => safe e (List.mem_cons_of_mem _ he)).trans
      ((copy_step_frame (s := actual) code live p noWrite).trans (env.keeps step start p held))

private theorem audit_linked {outer : BorrowScope} {events : List Event}
    (safe : ∀ e ∈ linkedTrace events, CallAccess outer (InstructionObservation.access e)) :
    ∀ e ∈ events, Discv5.Hash.X86_64.AllowedEvent outer e := by
  rintro ⟨pc, i, data⟩ h
  exact safe (.inl (pc, i, data)) (List.mem_map_of_mem h)

private theorem audit_copy {outer : BorrowScope} {events : List Observation}
    (safe : ∀ e ∈ copyTrace events, CallAccess outer (InstructionObservation.access e)) :
    ∀ e ∈ events, CopyAccess outer e := by
  intro e h
  have checked := safe (.inr e) (List.mem_map_of_mem h)
  exact ⟨fun i hi => checked.1 _ (.inl ⟨i, hi, rfl⟩),
    fun a n read i hi => checked.1 _ (.inr ⟨a, n, read, i, hi, rfl⟩), checked.2.1⟩

theorem CopyObserves.frame {outer : BorrowScope} {env : Environment outer} {base : Val} {layout : LinkLayout}
    {a : Authority} {part : Piece} {tick next : Nat} {s out : Cpu} {trace : List InstructionObservation}
    (run : CopyObserves env base layout a part tick next s out trace)
    (p : Val) (held : outer.protected p) (readonly : ¬outer.exclusive p) :
    out.mem.read p = s.mem.read p := by
  obtain ⟨mem, body, args, copy, rfl, _, _, safe⟩ := run
  exact (copy.keeps_protected (audit_copy fun e he => safe e (List.mem_append_right _ he)) p held readonly).trans
    (linked_schedule_frame args (audit_linked fun e he => safe e (List.mem_append_left _ he)) p held readonly)

theorem HashObserves.frame {outer : BorrowScope} {env : Environment outer} {base sha keccak : Val}
    {layout : LinkLayout} {a : Authority} {shaWord keccakWord : UInt32}
    {tick next : Nat} {s out : Cpu} {trace : List InstructionObservation}
    (run : HashObserves env base layout a sha keccak shaWord keccakWord tick next s out trace)
    (p : Val) (held : outer.protected p) (readonly : ¬outer.exclusive p) :
    out.mem.read p = s.mem.read p := by
  obtain ⟨mem, events, loan, owned, setup, body, _, rfl, _, _, selector, bodySafe, safe⟩ := run
  have argsSafe : ∀ e ∈ hashCallerTrace layout s, Discv5.Hash.X86_64.AllowedEvent outer e := by
    intro e he
    have combined := audit_linked safe
    exact combined e (List.mem_append_left _ he)
  exact (scheduled_sha_frame_of_access body outer bodySafe selector p readonly
      (fun step cpu => env.keeps step cpu p held)).trans
    (linked_schedule_frame setup argsSafe p held readonly)

theorem VerifyObserves.frame {outer : BorrowScope} {env : Environment outer} {base : Val} {layout : LinkLayout}
    {a b : Authority} {tick : Nat} {s out : Cpu} {trace : List InstructionObservation}
    (run : VerifyObserves env base layout a b tick s out trace)
    (p : Val) (held : outer.protected p) (readonly : ¬outer.exclusive p) :
    out.mem.read p = s.mem.read p := by
  obtain ⟨entered, prepared, returned, events, setup, call, body, tail, rfl, _, safe⟩ := run
  have check := audit_linked safe
  have setupSafe : ∀ e ∈ parentTrace verifySetup s, Discv5.Hash.X86_64.AllowedEvent outer e :=
    fun e h => check e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ h)))
  have callSafe : ∀ e ∈ [( (execute verifySetup s).rip, Edge.verify.branch layout,
      [⟨true, (execute verifySetup s).regs.get .rsp - 8#64, 8⟩])], Discv5.Hash.X86_64.AllowedEvent outer e :=
    fun e h => check e (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ h)))
  have bodySafe : ∀ e ∈ events, Discv5.Hash.X86_64.AllowedEvent outer e :=
    fun e h => check e (List.mem_append_left _ (List.mem_append_right _ h))
  have tailSafe : ∀ e ∈ returnTrace returned, Discv5.Hash.X86_64.AllowedEvent outer e :=
    fun e h => check e (List.mem_append_right _ h)
  exact (linked_schedule_frame tail tailSafe p held readonly).trans
    ((linked_schedule_frame body bodySafe p held readonly).trans
      ((linked_schedule_frame call callSafe p held readonly).trans
        (linked_schedule_frame setup setupSafe p held readonly)))

theorem ObservedInvocation.frame {outer : BorrowScope} {env : Environment outer}
    {base sha keccak : Val} {layout : LinkLayout} {caller verifier : Authority}
    {shaWord keccakWord : UInt32} {tick : Nat} {initial final : Cpu} {trace : List InstructionObservation}
    (run : ObservedInvocation env base layout caller verifier sha keccak shaWord keccakWord tick initial final trace)
    (p : Val) (held : outer.protected p) (readonly : ¬outer.exclusive p) :
    final.mem.read p = initial.mem.read p := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, d, c, e, r, h, v, _⟩ := run.stages
  exact (v.frame p held readonly).trans ((h.frame p held readonly).trans
    ((r.frame p held readonly).trans ((e.frame p held readonly).trans
      ((c.frame p held readonly).trans (d.frame p held readonly)))))

end Discv5.IDVerify.X86_64
