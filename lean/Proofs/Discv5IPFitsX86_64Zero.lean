import Proofs.Discv5IPFitsX86_64LoopStart

namespace Discv5.IPFits.X86_64

open X86

set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

theorem store_zero {g : Grants} {initial s : Cpu} {i j : Site}
    (entry : Entry g initial) (cursor : Cursor initial i s) (off : Nat) (len : Nat)
    (instruction : instructionAt i = ⟨.mov .q (.mem {base := some .rsp, disp := BitVec.ofNat 64 off}) (.imm 0), len⟩)
    (delta : offsets[i.val]! + len = offsets[j.val]!) (fit : off + 8 ≤ 40) :
    let address := scratchWord initial (BitVec.ofNat 64 off)
    let t := {s with mem := s.mem.writeSize .q address 0, rip := sitePC initial.rip j}
    Replay initial.rip (returnPC initial) s [⟨sitePC initial.rip i, len, none, some (address, 8)⟩] t ∧
      Cursor initial j t := by
  let ea : Ea := {base := some .rsp, disp := BitVec.ofNat 64 off}
  let address := scratchWord initial (BitVec.ofNat 64 off)
  let t := {s with mem := s.mem.writeSize .q address 0, rip := sitePC initial.rip j}
  have located : ea.addr s (s.rip + BitVec.ofNat 64 len) = address := by
    change s.regs.rsp + 0#64 + BitVec.ofNat 64 off = _
    rw [BitVec.add_zero, cursor.sp]
    rfl
  have store : step (instructionAt i) s = t := by
    rw [instruction]
    simp [step, Cpu.stopped, cursor.live, wellFormed2, Operand.isMem, Cpu.readOperand,
      Cpu.writeOperand, Cpu.writeMem, Cpu.setRip, Value.trunc, Size.mask]
    change ({base := some .rsp, disp := BitVec.ofNat 64 off} : Ea).offset s
      (s.rip + BitVec.ofNat 64 len) = address at located
    rw [located, cursor.here, next_pc _ _ _ _ delta]
    simp [t, cursor.live]
  have ran := cursor.retireAt entry store
  rw [instruction] at ran
  change Replay initial.rip (returnPC initial) s
    [⟨s.rip, len, none, some (ea.addr s (s.rip + BitVec.ofNat 64 len), 8)⟩] t at ran
  rw [located, cursor.here] at ran
  exact ⟨ran, cursor.storeFrame rfl rfl rfl rfl (workWord (off := off) entry fit)⟩

private theorem retained_scratch (s : Cpu) (initial : Cpu) (written observed : Nat)
    (w : written = 0 ∨ written = 8) (r : observed = 16 ∨ observed = 24) :
    (s.mem.writeSize .q (scratchWord initial (BitVec.ofNat 64 written)) 0).readSize .q
        (scratchWord initial (BitVec.ofNat 64 observed)) =
      s.mem.readSize .q (scratchWord initial (BitVec.ofNat 64 observed)) := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro k hk
  apply Discv5.Bucket.X86_64.writeN_outside
  intro i hi impossible
  change i < 8 at hi
  have ks : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
  have is : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
  rcases w with rfl | rfl <;> rcases r with rfl | rfl <;>
    rcases ks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases is with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [scratchWord] at impossible <;> bv_decide

theorem initialize_counts {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 30 s) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧
      Cursor initial 32 t ∧ t.regs = s.regs ∧
      t.mem.readSize .q (scratchWord initial 0) = 0 ∧
      t.mem.readSize .q (scratchWord initial 8) = 0 ∧
      t.mem.readSize .q (scratchWord initial 16) = s.mem.readSize .q (scratchWord initial 16) ∧
      t.mem.readSize .q (scratchWord initial 24) = s.mem.readSize .q (scratchWord initial 24) ∧
      t.flags.df = s.flags.df ∧ trace.length = 2 := by
  obtain ⟨first, c31⟩ := store_zero (j := 31) entry cursor 0 8 rfl rfl (by decide)
  obtain ⟨second, c32⟩ := store_zero (j := 32) entry c31 8 9 rfl rfl (by decide)
  let a := {s with mem := s.mem.writeSize .q (scratchWord initial 0) 0, rip := sitePC initial.rip 31}
  let b := {a with mem := a.mem.writeSize .q (scratchWord initial 8) 0, rip := sitePC initial.rip 32}
  have keep : b.mem.readSize .q (scratchWord initial 0) = a.mem.readSize .q (scratchWord initial 0) := by
    apply Discv5.Bucket.X86_64.read_word_unchanged
    intro k hk
    apply Discv5.Bucket.X86_64.writeN_outside
    intro i hi impossible
    change i < 8 at hi
    have ks : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 := by omega
    have is : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by omega
    rcases ks with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases is with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [scratchWord] at impossible <;> bv_decide
  refine ⟨b, _, first.append second, c32, rfl, ?_, ?_, ?_, ?_, rfl, rfl⟩
  · rw [keep]
    exact Discv5.Bucket.X86_64.read_write_word _ _ _
  · exact Discv5.Bucket.X86_64.read_write_word _ _ _
  · exact (retained_scratch a initial 8 16 (Or.inr rfl) (Or.inl rfl)).trans
      (retained_scratch s initial 0 16 (Or.inl rfl) (Or.inl rfl))
  · exact (retained_scratch a initial 8 24 (Or.inr rfl) (Or.inr rfl)).trans
      (retained_scratch s initial 0 24 (Or.inl rfl) (Or.inr rfl))

structure ScanStart (initial s : Cpu) : Prop where
  args : Arguments initial s
  pointer : s.regs.r13 = tableBase initial
  remaining : s.regs.r14 = BitVec.ofNat 64 slots
  prefixBits : (s.mem.readSize .q (scratchWord initial 16)).toNat = (policy initial).prefix (candidate initial)
  tableCount : s.mem.readSize .q (scratchWord initial 0) = 0
  bucketCount : s.mem.readSize .q (scratchWord initial 8) = 0

theorem begin_scan {g : Grants} {initial s : Cpu} (entry : Entry g initial)
    (cursor : Cursor initial 22 s) (args : Arguments initial s) :
    ∃ t trace, Replay initial.rip (returnPC initial) s trace t ∧ Cursor initial 32 t ∧
      ScanStart initial t ∧ t.flags.df = s.flags.df ∧ trace.length ≤ 10 := by
  obtain ⟨u, first, setup, c30, argsU, pointer, count, bits, dfU, bound⟩ := prepare_scan entry cursor args
  obtain ⟨t, second, zeroed, c32, regs, table, bucket, same16, same24, dfT, length⟩ :=
    initialize_counts entry c30
  have argsT : Arguments initial t := by
    exact ⟨(congrArg (fun r : Regs => r.rbx) regs).trans argsU.candidate,
      (congrArg (fun r : Regs => r.rbp) regs).trans argsU.bucket,
      (congrArg (fun r : Regs => r.r12) regs).trans argsU.exclude, same24.trans argsU.state⟩
  refine ⟨t, _, setup.append zeroed, c32, ⟨argsT, ?_, ?_, ?_, table, bucket⟩, dfT.trans dfU, ?_⟩
  · exact (congrArg (fun r : Regs => r.r13) regs).trans pointer
  · exact (congrArg (fun r : Regs => r.r14) regs).trans count
  · exact (congrArg BitVec.toNat same16).trans bits
  · simp only [List.length_append, length]
    omega


end Discv5.IPFits.X86_64
