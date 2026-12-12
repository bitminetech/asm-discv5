import ImportedProofs.Discv5PacketDecode.X86_64.LoadBE
import ImportedProofs.Discv5PacketDecode.X86_64.Placement

namespace Discv5.PacketDecode.X86_64.LoadBESchedule

open X86 Crypto.Baseline Discv5.LoadBE.X86_64
open Crypto.X86_64 (Environment)

/-- Use the exact fetch span licensed by the callee and the actual optional data observation. -/
def Accesses (base : Val) (event : Access) : AccessEvent where
  reads p := (∃ (site : Nat × Instr), site ∈ instructionSites ∧
      event.1 = base + BitVec.ofNat 64 site.1 ∧
      ∃ i < site.2.len, p = event.1 + BitVec.ofNat 64 i) ∨
    ∃ address width, event.2 = some (address, width) ∧
      ∃ i < width, p = address + BitVec.ofNat 64 i
  writes _ := False
  releases _ := False
  changesProtection _ := False

private theorem unique_site (a b : Nat × Instr) (ha : a ∈ instructionSites)
    (hb : b ∈ instructionSites) (same : a.1 = b.1) : a = b := by
  have unique : ∀ a ∈ instructionSites, ∀ b ∈ instructionSites,
      a.1 = b.1 → a = b := by decide +kernel
  exact unique a ha b hb same

theorem authority {g : Discv5.LoadBE.X86_64.Authority} {initial : Cpu} {n : Nat} {e : Access} {scope : BorrowScope}
    (granted : Granted g initial n e)
    (image : ∀ p, (code initial).Contains p → scope.protected p)
    (source : ∀ p, (borrowed initial n).Contains p → scope.protected p)
    (stack : ∀ p, (returnWord initial).Contains p → scope.protected p) :
    CallAccess scope (Accesses initial.rip e) := by
  refine ⟨?_, fun _ h => h.elim, fun _ h => h, fun _ h => h⟩
  rintro _ (⟨site, present, ip, i, fit, rfl⟩ | ⟨address, width, observation, i, fit, rfl⟩)
  · obtain ⟨expected, allowed, pc, fetched⟩ := granted.1
    have offsets : BitVec.ofNat 64 site.1 = BitVec.ofNat 64 expected.1 :=
      by have eq := ip.symm.trans pc; bv_omega
    have bounded (s : Nat × Instr) (inSites : s ∈ instructionSites) : s.1 < 2 ^ 64 := by
      have each : ∀ t ∈ instructionSites, t.1 < 2 ^ 64 := by decide +kernel
      exact each s inSites
    have same := congrArg BitVec.toNat offsets
    simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (bounded _ present),
      Nat.mod_eq_of_lt (bounded _ allowed)] at same
    obtain rfl := unique_site site expected present allowed same
    exact image _ (fetched i fit).1
  · rcases granted.2 address width observation with ⟨rfl, valid, _⟩ | ⟨rfl, _, valid⟩
    · have : i = 0 := by omega
      simpa [this] using source address valid
    · exact stack _ (valid i fit).1

inductive Scheduled (base : Val) {scope : BorrowScope} (env : Environment scope) :
    Nat → Cpu → List Access → Cpu → Prop where
  | nil (tick s) : Scheduled base env tick s [] s
  | next {tick : Nat} {s out : Cpu} {op : Instr} {tail : List Access}
      (live : s.ms = none) (fetched : Discv5.LoadBE.X86_64.fetch base {s with mem := env.memory tick s} = some op)
      (known : op ∈ instructions) (memory : (step op {s with mem := env.memory tick s}).mem = env.memory tick s)
      (authorized : CallAccess scope (Accesses base (observe op s)))
      (race : ¬DataRace (Accesses base (observe op s)) (env.event tick s))
      (later : Scheduled base env (tick + 1) (step op {s with mem := env.memory tick s}) tail out) :
      Scheduled base env tick s (observe op s :: tail) out

private theorem step_overlay {s : Cpu} {m : Mem} {op : Instr} {scope : BorrowScope} {base : Val}
    (live : s.ms = none) (known : op ∈ instructions)
    (grant : CallAccess scope (Accesses base (observe op s)))
    (agrees : KeepsBorrowed scope s.mem.read m.read) :
    step op {s with mem := m} = {step op s with mem := m} := by
  simp only [instructions, List.mem_cons, List.not_mem_nil, or_false] at known
  rcases known with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals
    try simp only [clear, test, branch, shiftByte, combine, advancePointer, decreaseCount, again,
      step, Cpu.stopped, live, Option.isSome_none, Bool.false_eq_true, if_false, Op.lockIllegal,
      Cpu.readOperand, Cpu.writeOperand, Cpu.getReg, Cpu.setReg, Cpu.setFlags, Cpu.setRip,
      Cpu.setRipChecked, Cpu.undefBit, Cpu.halt]
    try rfl
  · split <;> (try split) <;> (try split) <;> rfl
  · have observed : (observe loadByte s).2 = some (s.regs.rdi, 1) := by
      simp [observe, loadByte, Ea.addr, Ea.offset, Regs.get, Size.bytes]
    have held : m.readSize .b s.regs.rdi = s.mem.readSize .b s.regs.rdi := by
      apply Mem.readN_congr
      intro i fit
      exact agrees _ (grant.1 _ (.inr ⟨_, _, observed, i, fit, rfl⟩))
    have address : s.regs.rdi + 0 + 0 = s.regs.rdi := by bv_omega
    simp only [loadByte, Cpu.readMem, Ea.addr, Ea.offset, Regs.get, Bool.false_eq_true,
      if_false, address, held]
    split <;> rfl
  · split <;> (try split) <;> rfl
  · have held : m.readSize .q s.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      apply Mem.readN_congr
      intro i fit
      exact agrees _ (grant.1 _ (.inr ⟨_, _, rfl, i, fit, rfl⟩))
    simp only [ret, Cpu.readMem, Regs.get, held]
    split <;> (try split) <;> rfl

theorem stable {base : Val} {s out : Cpu} {trace : List Access} {scope : BorrowScope}
    (run : Retires base s trace out) (env : Environment scope)
    (codeHeld : ∀ i < byteImage.length, scope.protected (base + BitVec.ofNat 64 i))
    (authorized : ∀ e ∈ trace, CallAccess scope (Accesses base e))
    (tick : Nat) (m : Mem) (held : KeepsBorrowed scope s.mem.read m.read) :
    ∃ memory, Scheduled base env tick {s with mem := m} trace {out with mem := memory} ∧
      KeepsBorrowed scope out.mem.read memory.read := by
  induction run generalizing tick m with
  | done => exact ⟨m, .nil _ _, held⟩
  | @next s out tail op live fetched known unchanged _ ih =>
    let current : Cpu := {s with mem := m}
    let incoming := env.memory tick current
    have same := held.trans (env.keeps tick current)
    have image : memoryImage base incoming = memoryImage base s.mem := by
      apply List.map_congr_left
      intro i present
      exact congrArg UInt8.ofBitVec (same _ (codeHeld i (List.mem_range.mp present)))
    have decoded : Discv5.LoadBE.X86_64.fetch base {current with mem := incoming} = some op := by
      simpa only [Discv5.LoadBE.X86_64.fetch, show current.rip = s.rip from rfl, image] using fetched
    have rights := authorized _ List.mem_cons_self
    have stepEq := step_overlay live known rights same
    have kept : KeepsBorrowed scope (step op s).mem.read incoming.read := unchanged ▸ same
    obtain ⟨memory, execution, preserved⟩ :=
      ih (fun e h => authorized _ (List.mem_cons_of_mem _ h)) (tick + 1) incoming kept
    have observation : observe op current = observe op s := by unfold observe; split <;> rfl
    have running : current.ms = none := live
    have memoryEq : (step op {current with mem := incoming}).mem = incoming := congrArg Cpu.mem stepEq
    have nextRun : Scheduled base env (tick + 1) (step op {current with mem := incoming})
        tail {out with mem := memory} := by
      change Scheduled base env (tick + 1) (step op {s with mem := incoming}) tail _
      rw [stepEq]
      exact execution
    refine ⟨memory, ?_, preserved⟩
    rw [← observation]
    exact .next running decoded known memoryEq (observation ▸ rights)
      (borrow_accesses_race_free scope _ _ (observation ▸ rights) (env.permitted tick current)) nextRun

end Discv5.PacketDecode.X86_64.LoadBESchedule

namespace Discv5.PacketDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Environment)

theorem Entry.loadBE_scheduled {p : Program} {a : Authority} {initial child out : Cpu}
    {packet : ByteList} {node : EthLibPacket.Networking.Discv5.NodeId}
    {events : List Discv5.LoadBE.X86_64.Access}
    (entry : Entry p a initial packet node) (loan : SequenceLoan p initial child packet.size)
    (run : Discv5.LoadBE.X86_64.Completed child out events)
    (peer : Environment (p.scope initial packet.size)) (tick : Nat) (m : Mem)
    (held : KeepsBorrowed (p.scope initial packet.size) child.mem.read m.read) :
    ∃ memory, LoadBESchedule.Scheduled child.rip peer tick
      {child with mem := m} events {out with mem := memory} ∧
      KeepsBorrowed (p.scope initial packet.size) out.mem.read memory.read := by
  have ready := entry.loadBE_entry loan
  have granted := (_root_.X86_64.discv5_load_be.equal.memorySafety _ _ _ _ _ ready run).1
  have codeHeld (x : Val) (h : (Discv5.LoadBE.X86_64.code child).Contains x) :
      (p.scope initial packet.size).protected x := by
    apply Or.inl
    apply Program.executable_shared
    exact .inr (.inr (.inl (by simpa only [Discv5.LoadBE.X86_64.code, Program.loadBECode,
      loan.pc, Discv5.Baseline.Region.Contains, Region.Contains] using h)))
  apply LoadBESchedule.stable run.1 peer _ _ tick m held
  · intro i fit
    apply codeHeld
    exact Crypto.ARM64.Imported.caller_region_contains_offset
      (⟨child.rip, Discv5.LoadBE.X86_64.byteImage.length⟩ : Region) ready.codeExtent i fit
  · intro event member
    exact LoadBESchedule.authority (granted event member) codeHeld loan.sourceHeld
      (fun x h => .inr (loan.stackHeld x h))

end Discv5.PacketDecode.X86_64
