import Proofs.Discv5CopyX86_64
import Requirements.Discv5CopyX86_64
import X86.Theorems

namespace Discv5.Copy.X86_64
open X86

def ReadEq (m n : Mem) : Prop := ∀ a, m.read a = n.read a

private theorem fetch_peer {base : Val} {original patched : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch original patched a b)
    (outside : ∀ i, i < Image.x86_64.length → base + BitVec.ofNat 64 i ≠ a) :
    fetch base patched = fetch base original := by
  have pc := congrArg Cpu.rip related.1
  have bytes : memoryImage base patched.mem = memoryImage base original.mem := by
    unfold memoryImage
    apply List.map_congr_left
    intro i member
    rw [related.2, Mem.read_write_ne _ _ _ _ (outside i (List.mem_range.mp member))]
  unfold fetch
  rw [pc, bytes]

private theorem observe_mem (s : Cpu) (m : Mem) (i : Instr) : observe { s with mem := m } i = observe s i := by
  unfold observe
  split <;> rfl

private theorem readN_eq {m m' : Mem} (p : Val) (n : Nat)
    (same : ∀ i, i < n → m.read (p + BitVec.ofNat 64 i) = m'.read (p + BitVec.ofNat 64 i)) :
    m.readN p n = m'.readN p n := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    have front : m.read p = m'.read p := by simpa using same 0 (by omega)
    have rest (i : Nat) (inside : i < n) :
        m.read (p + 1#64 + BitVec.ofNat 64 i) = m'.read (p + 1#64 + BitVec.ofNat 64 i) := by
      rw [BitVec.add_assoc, show 1#64 = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add]
      exact same (1 + i) (by omega)
    simp only [Mem.readN, front]
    exact congrArg (fun v : Val => (v <<< 8) ||| (m'.read p).setWidth 64) (ih _ rest)

private theorem readEq_patch {m m' : Mem} (same : ReadEq m m') (a : Val) (b : BitVec 8) :
    ReadEq (m.write a b) (m'.write a b) := by
  intro p
  by_cases eq : p = a
  · subst p
    simp
  · simpa only [Mem.read_write_ne _ _ _ _ eq] using same p

private theorem write_commute (m : Mem) (a p : Val) (b v : BitVec 8) (apart : a ≠ p) :
    ReadEq ((m.write a b).write p v) ((m.write p v).write a b) := by
  intro q
  by_cases left : q = a
  · subst q
    simp [apart]
  · by_cases right : q = p
    · subst q
      simp [apart.symm]
    · simp [left, right]

theorem Retires.forward {base stop : Val} {s t : Cpu} {trace : List Observation}
    (run : Retires base stop s trace t) (clear : s.flags.df = false) : t.flags.df = false := by
  induction run with
  | done => exact clear
  | @next state _ inst _ live _ fetched _ ih =>
    apply ih
    dsimp only [fetch] at fetched
    split at fetched
    · have member := decode_member fetched
      simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl
      · rw [loadCounter, step_mov_reg_reg .q .rcx .rdx live]
        exact clear
      · by_cases zero : state.regs.rcx = 0
        · rw [iterationExit _ live zero]; exact clear
        · rw [iteration _ live clear zero]; exact clear
      · rw [setResult, step_mov_reg_reg .q .rax .rdi live]
        exact clear
      · by_cases allowed : canonical (state.readMem .q (state.regs.get .rsp)) = true
        · rw [ret, step_ret_taken live allowed]; exact clear
        · simp only [Cpu.readMem] at allowed
          simp [ret, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readMem, allowed, Cpu.halt, clear]
    · contradiction

private theorem step_peer {s t : Cpu} {a : Val} {b : BitVec 8}
    (related : RelatedPatch s t a b) (live : s.ms = none) (direction : s.flags.df = false)
    (inst : Instr) (member : inst ∈ instructions)
    (noRead : ∀ p n, (observe s inst).read = some (p, n) →
      ∀ i, i < n → p + BitVec.ofNat 64 i ≠ a)
    (noWrite : ∀ p, (observe s inst).write = some p → a ≠ p) :
    RelatedPatch (step inst s) (step inst t) a b := by
  let mem := t.mem
  have sm : t = {s with mem := mem} := related.1
  have memory : ReadEq mem (s.mem.write a b) := related.2
  have livePatched : ({s with mem := mem} : Cpu).ms = none := live
  rw [sm]
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at member
  rcases member with rfl | rfl | rfl | rfl
  · rw [loadCounter, step_mov_reg_reg .q .rcx .rdx live, step_mov_reg_reg .q .rcx .rdx livePatched]
    exact ⟨rfl, memory⟩
  · by_cases zero : s.regs.rcx = 0
    · rw [iterationExit _ live zero, iterationExit _ livePatched zero]
      exact ⟨rfl, memory⟩
    · have readAddr : (observe s copyBytes).read = some (s.regs.rsi, 1) := by
        simp only [observe, copyBytes, if_neg zero]
      have writeAddr : (observe s copyBytes).write = some s.regs.rdi := by
        simp only [observe, copyBytes, if_neg zero]
      have apart : s.regs.rsi ≠ a := by simpa using noRead _ _ readAddr 0 (by omega)
      have sameByte : mem.read s.regs.rsi = s.mem.read s.regs.rsi := by
        rw [memory, Mem.read_write_ne _ _ _ _ apart]
      rw [iteration _ live direction zero, iteration _ livePatched direction zero]
      refine ⟨rfl, ?_⟩
      change ReadEq (mem.write s.regs.rdi (mem.read s.regs.rsi)) (s.mem.write s.regs.rdi _ |>.write a b)
      rw [sameByte]
      intro addr
      exact (readEq_patch memory _ _ addr).trans (write_commute _ _ _ _ _ (noWrite _ writeAddr) addr)
  · rw [setResult, step_mov_reg_reg .q .rax .rdi live, step_mov_reg_reg .q .rax .rdi livePatched]
    exact ⟨rfl, memory⟩
  · have link : mem.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      apply readN_eq
      intro i valid
      rw [memory, Mem.read_write_ne _ _ _ _ (noRead _ _ rfl i valid)]
    by_cases allowed : canonical (s.mem.readSize .q s.regs.rsp) = true
    · have allowed' : canonical (mem.readSize .q s.regs.rsp) = true := by rwa [link]
      rw [ret, step_ret_taken live allowed, step_ret_taken livePatched allowed']
      have eq : ({s with mem := mem} : Cpu).readMem .q (s.regs.get .rsp) = s.readMem .q (s.regs.get .rsp) := link
      rw [eq]
      exact ⟨rfl, memory⟩
    · have allowed' : canonical (mem.readSize .q s.regs.rsp) = false := by rw [link]; simpa using allowed
      simp [ret, step, Cpu.stopped, live, Op.lockIllegal, Cpu.readMem, Regs.get, show
        canonical (s.mem.readSize .q s.regs.rsp) = false by simpa using allowed,
        allowed', Cpu.halt, RelatedPatch]
      exact memory

theorem suffix_peer {base stop : Val} {s t : Cpu} {trace : List Observation}
    (run : Retires base stop s trace t) (forward : s.flags.df = false) (a : Val) (b : BitVec 8)
    (code : ∀ i, i < Image.x86_64.length → base + BitVec.ofNat 64 i ≠ a)
    (read : ∀ e ∈ trace, ∀ p n, e.read = some (p, n) → ∀ i, i < n → p + BitVec.ofNat 64 i ≠ a)
    (write : ∀ e ∈ trace, ∀ p, e.write = some p → a ≠ p)
    (patchedStart : Cpu) (initial : RelatedPatch s patchedStart a b) :
    ∃ patchedFinish, Retires base stop patchedStart trace patchedFinish ∧ RelatedPatch t patchedFinish a b := by
  induction run generalizing patchedStart with
  | done => exact ⟨patchedStart, .done _, initial⟩
  | @next s _ inst tail live before fetched originalTail ih =>
    have member : inst ∈ instructions := by
      dsimp only [fetch] at fetched
      split at fetched
      · exact decode_member fetched
      · contradiction
    have afterDF : (step inst s).flags.df = false :=
      (Retires.next (base := base) (returnPC := stop) live before fetched (.done _)).forward forward
    have same := step_peer initial live forward inst member (read _ List.mem_cons_self) (write _ List.mem_cons_self)
    obtain ⟨later, remaining, related⟩ :=
      ih afterDF (fun e h => read e (List.mem_cons_of_mem _ h))
        (fun e h => write e (List.mem_cons_of_mem _ h)) _ same
    have running : patchedStart.ms = none := (congrArg Cpu.ms initial.1).trans live
    have rip := congrArg Cpu.rip initial.1
    have notReturn : patchedStart.rip ≠ stop := rip ▸ before
    have mapped := (fetch_peer initial code).trans fetched
    have observed : observe patchedStart inst = observe s inst :=
      (congrArg (fun state => observe state inst) initial.1).trans (observe_mem _ _ _)
    exact ⟨later, observed ▸ Retires.next running notReturn mapped remaining, related⟩

end Discv5.Copy.X86_64
