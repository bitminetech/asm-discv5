import Proofs.Discv5WakeupX86_64Round

namespace Discv5.Wakeup.X86_64

open X86 Discv5.Baseline

def requestAt (memory : Mem) (address : Address) : Request :=
  ⟨memory.read (address+124), memory.readSize .q (address+128)⟩

def requestsAt (memory : Mem) (address : Address) : Nat → List Request
  | 0 => []
  | n + 1 => requestAt memory address :: requestsAt memory (address + 152) n

def selectRequest (current : Address) (request : Request) : Address :=
  if request.state ≠ 0 && request.deadline < current then request.deadline else current

def slotTrace (base address : Address) (flag : BitVec 8) : List Access :=
  [reading base 17 (address + 124) 1, plain base 18] ++
    (if flag = 0#8 then [] else takeTrace base address) ++ advanceTrace base

def scanTrace (base address : Address) (memory : Mem) : Nat → List Access
  | 0 => []
  | n + 1 =>
    slotTrace base address (requestAt memory address).state ++ scanTrace base (address + 152) memory n

theorem scan_slots {base stop : Address} {s : Cpu} (n : Nat) (bound : n < 2^64)
    (cursor : Cursor base stop (if n = 0 then 25 else 17) s)
    (known : s.regs.rdx = BitVec.ofNat 64 n)
    (canSkip : canonical (sitePC base 22) = true) (canLoop : canonical (sitePC base 17) = true) :
    ∃ t, Replay base stop s (scanTrace base s.regs.rcx s.mem n) t ∧ Cursor base stop 25 t ∧
      t.mem = s.mem ∧ t.regs.r15 = s.regs.r15 ∧ t.regs.rsp = s.regs.rsp ∧
      t.regs.rbp = (requestsAt s.mem s.regs.rcx n).foldl selectRequest s.regs.rbp ∧ SystemPreserved s t := by
  induction n generalizing s with
  | zero => exact ⟨s, .done s, cursor, rfl, rfl, rfl, rfl, ⟨rfl,rfl,rfl,rfl⟩⟩
  | succ n ih =>
    change Cursor base stop 17 s at cursor
    obtain ⟨t, first, next, memory, address, num, arg, sp, value, sys⟩ := one_round cursor canSkip canLoop
    have one : s.regs.rdx = 1#64 ↔ n = 0 := by
      rw [known, ← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt bound]
      change n + 1 = 1 ↔ n = 0
      omega
    have next' : Cursor base stop (if n = 0 then 25 else 17) t := by
      simpa only [advancedSite, one] using next
    have num' : t.regs.rdx = BitVec.ofNat 64 n := by
      rw [num, known, BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    obtain ⟨final, run, finish, same, argv, finalSp, wake, afterSystem⟩ := ih (s:=t) (by omega) next' num'
    refine ⟨final, ?_, finish, same.trans memory, argv.trans arg, finalSp.trans sp, ?_, sys.trans afterSystem⟩
    · rw [memory, address] at run
      exact first.append run
    · rw [wake, memory, address, value]
      change List.foldl selectRequest _ (requestsAt s.mem (s.regs.rcx + 152) n) =
        List.foldl selectRequest (selectRequest _ (requestAt s.mem s.regs.rcx)) (requestsAt s.mem (s.regs.rcx + 152) n)
      congr 1
      unfold selectRequest chooseEarlier requestAt marker slotTime
      by_cases empty : s.mem.read (s.regs.rcx + 124#64) = 0#8 <;> simp [BitVec.lt_def, empty]

end Discv5.Wakeup.X86_64
