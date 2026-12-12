import ImportedProofs.Discv5SendWhoareyouX86_64.SendLayout

namespace Discv5.SendWhoareyou.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid)

namespace SendNative

open Discv5.SendPacket.X86_64

def codeRegions (send : Val) : List Discv5.Baseline.Region :=
  [⟨send, 110⟩, ⟨actionPC send, 100⟩, ⟨zeroPC send, 11⟩, ⟨copyPC send, 9⟩]

theorem code_regions {send : Val} {s : Cpu} (pc : s.rip = send) :
    imageRegions s = codeRegions send := by
  simp [imageRegions, codeRegions, callerCode, actionCode, zeroCode, copyCode, pc]

structure Loaded (s : Cpu) (send : Val) : Prop where
  wrapper : ImageLoaded send s.mem
  action : Discv5.Action.X86_64.ImageLoaded (actionPC send) s.mem
  zero : Discv5.Zero.X86_64.ImageLoaded (zeroPC send) s.mem
  copy : Discv5.Copy.X86_64.ImageLoaded (copyPC send) s.mem

structure QueueLoan (s : Cpu) (actual : Nat) : Prop where
  valid : (⟨Discv5.Action.X86_64.buffer s, actual⟩ : Crypto.Baseline.Region).Valid
  capacity : Discv5.Action.X86_64.capacity s = actual
  fits : Discv5.Action.bufferHeader + Discv5.Action.X86_64.used s ≤ actual
  aligned : Discv5.Action.X86_64.used s % 8 = 0

def queueRegion (s : Cpu) (actual : Nat) : Crypto.Baseline.Region :=
  ⟨Discv5.Action.X86_64.buffer s, actual⟩

theorem queue_region {original child : Cpu} {actual : Nat}
    (layout : SendLayout original child) (loan : QueueLoan original actual)
    (scratchWord : (regionSlice (scratchRegion original) 16 8).Valid)
    (sameScratch : ∀ p, (regionSlice (scratchRegion original) 16 8).Contains p →
      child.mem.read p = original.mem.read p)
    (sameHeader : ∀ p, (queueRegion original actual).Contains p → child.mem.read p = original.mem.read p) :
    QueueLoan child actual ∧
      Discv5.Action.X86_64.loan child = discv5Region (queueRegion original actual) := by
  let A := Discv5.Action.X86_64.buffer original
  have sameBuffer : Discv5.Action.X86_64.buffer child = A := by
    unfold Discv5.Action.X86_64.buffer Discv5.Action.X86_64.scratchField A
    rw [layout.context]
    apply Discv5.Reseed.X86_64.read_word_congr
    intro i hi
    apply sameScratch
    have valid : (regionSlice (scratchRegion original) 16 8).Valid := scratchWord
    exact Crypto.ARM64.Imported.caller_region_contains_offset _ valid i hi
  have enough := loan.fits
  change 24 + Discv5.Action.X86_64.used original ≤ actual at enough
  have word (off : Nat) (fits : off + 8 ≤ actual) :
      child.mem.readSize .q (A + BitVec.ofNat 64 off) =
        original.mem.readSize .q (A + BitVec.ofNat 64 off) := by
    apply Discv5.Reseed.X86_64.read_word_congr
    intro i hi
    apply sameHeader
    have atByte := Crypto.ARM64.Imported.caller_region_contains_offset
      (queueRegion original actual) loan.valid (off + i) (by change off + i < actual; omega)
    rw [BitVec.ofNat_add, ← BitVec.add_assoc] at atByte
    exact atByte
  have same : Discv5.Action.X86_64.capacity child = Discv5.Action.X86_64.capacity original ∧
      Discv5.Action.X86_64.used child = Discv5.Action.X86_64.used original := by
    unfold Discv5.Action.X86_64.capacity Discv5.Action.X86_64.used Discv5.Action.X86_64.countField
    rw [sameBuffer]
    have capacity := word 0 (by omega)
    rw [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at capacity
    have used := word 16 (by omega)
    exact ⟨congrArg BitVec.toNat capacity, congrArg BitVec.toNat used⟩
  refine ⟨⟨?_, same.1.trans loan.capacity, ?_, ?_⟩, ?_⟩
  · rw [sameBuffer]
    exact loan.valid
  · rw [same.2]
    exact loan.fits
  · rw [same.2]
    exact loan.aligned
  · simp [Discv5.Action.X86_64.loan, discv5Region, queueRegion, A, sameBuffer, same.1, loan.capacity]

theorem context_slice {original child : Cpu} (layout : SendLayout original child) :
    Discv5.Action.X86_64.scratchLoan child = discv5Region (regionSlice (scratchRegion original) 16 8) := by
  simp [Discv5.Action.X86_64.scratchLoan, Discv5.Action.X86_64.scratchField,
    discv5Region, regionSlice, scratchRegion, layout.context]

private theorem conversion (r : Crypto.Baseline.Region) (a : Val) :
    (discv5Region r).Contains a ↔ r.Contains a := Iff.rfl

theorem data_valid {original child : Cpu} (layout : SendLayout original child)
    (slot : (challengeRegion original).Valid) (scratch : (scratchRegion original).Valid)
    (stack : StackLoan original) :
    ∀ r ∈ [endpoint child, lengthWord child, input child, returnSlot child], r.Valid := by
  obtain ⟨endpointEq, len, packet⟩ := send_data_regions layout
  obtain ⟨_, _, ret⟩ := send_stack_regions layout
  rw [endpointEq, len, packet, ret]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro _ (rfl | rfl | rfl | rfl)
  · exact regionSlice_valid _ _ _ slot (by change 32 + 32 ≤ 136; decide)
  · exact regionSlice_valid _ _ _ scratch (by change 6792 + 8 ≤ 65536; decide)
  · exact regionSlice_valid _ _ _ scratch (by change 6800 + 63 ≤ 65536; decide)
  · exact regionSlice_valid _ _ _ (private_stack_valid stack) (by change 1424 + 8 ≤ 1488; decide)

theorem normal_stack {original child : Cpu} (layout : SendLayout original child)
    (stack : StackLoan original) : 128 ≤ child.regs.rsp.toNat ∧ child.regs.rsp.toNat % 16 = 8 := by
  rw [layout.stack]
  refine ⟨?_, stack_child_aligned stack⟩
  have lower := stack.lower
  have upper := original.regs.rsp.isLt
  rw [BitVec.toNat_sub]
  change 128 ≤ (2^64 - 64 + original.regs.rsp.toNat) % 2^64
  rw [show 2^64 - 64 + original.regs.rsp.toNat =
    (original.regs.rsp.toNat - 64) + 2^64 by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem embedded {r : Crypto.Baseline.Region} {off n : Nat}
    (valid : r.Valid) (fits : off + n ≤ r.bytes) (p : Val) :
    (discv5Region (regionSlice r off n)).Contains p → r.Contains p :=
  regionSlice_inside _ _ _ valid fits p

theorem stack_inside {original child : Cpu} (layout : SendLayout original child)
    (stackLoan : StackLoan original) (p : Val)
    (inChild : (stack child).Contains p ∨ (actionStack child).Contains p) :
    (privateStack original).Contains p := by
  obtain ⟨first, second, _⟩ := send_stack_regions layout
  rw [first, second] at inChild
  rcases inChild with h | h
  · exact embedded (private_stack_valid stackLoan) (by change 1360 + 64 ≤ 1488; decide) _ h
  · exact embedded (private_stack_valid stackLoan) (by change 1296 + 64 ≤ 1488; decide) _ h

theorem read_inside {original child : Cpu} (layout : SendLayout original child)
    (slot : (challengeRegion original).Valid) (scratch : (scratchRegion original).Valid)
    (stackLoan : StackLoan original) (r : Discv5.Baseline.Region)
    (which : r ∈ [endpoint child, lengthWord child, input child, returnSlot child,
      Discv5.Action.X86_64.scratchLoan child]) (p : Val) (inChild : r.Contains p) :
    (challengeRegion original).Contains p ∨ (scratchRegion original).Contains p ∨
      (privateStack original).Contains p := by
  obtain ⟨endpointEq, len, packet⟩ := send_data_regions layout
  obtain ⟨_, _, ret⟩ := send_stack_regions layout
  rw [endpointEq, len, packet, ret, context_slice layout] at which
  simp only [List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with rfl | rfl | rfl | rfl | rfl
  · exact .inl (embedded slot (by change 32 + 32 ≤ 136; decide) _ inChild)
  · exact .inr (.inl (embedded scratch (by change 6792 + 8 ≤ 65536; decide) _ inChild))
  · exact .inr (.inl (embedded scratch (by change 6800 + 63 ≤ 65536; decide) _ inChild))
  · exact .inr (.inr (embedded (private_stack_valid stackLoan) (by change 1424 + 8 ≤ 1488; decide) _ inChild))
  · exact .inr (.inl (embedded scratch (by change 16 + 8 ≤ 65536; decide) _ inChild))

theorem stacks_apart {original child : Cpu} {send : Val} {actual : Nat}
    (layout : SendLayout original child) (pc : child.rip = send)
    (slot : (challengeRegion original).Valid) (scratch : (scratchRegion original).Valid)
    (stackLoan : StackLoan original)
    (loan : Discv5.Action.X86_64.loan child = discv5Region (queueRegion original actual))
    (queue : (queueRegion original actual).Disjoint (privateStack original))
    (slotApart : (challengeRegion original).Disjoint (privateStack original))
    (scratchApart : (scratchRegion original).Disjoint (privateStack original))
    (codeApart : ∀ r ∈ codeRegions send, r.Disjoint (discv5Region (privateStack original))) :
    ∀ r ∈ Discv5.Action.X86_64.loan child :: readRegions child,
      r.Disjoint (stack child) ∧ r.Disjoint (actionStack child) := by
  have regionStack := private_stack_valid stackLoan
  obtain ⟨stackEq, actionEq, ret⟩ := send_stack_regions layout
  obtain ⟨endpointEq, len, packet⟩ := send_data_regions layout
  intro r member
  have apart (h : r.Disjoint (discv5Region (privateStack original))) :
      r.Disjoint (stack child) ∧ r.Disjoint (actionStack child) :=
    ⟨fun p occupied localByte => h p occupied (stack_inside layout stackLoan p (.inl localByte)),
      fun p occupied localByte => h p occupied (stack_inside layout stackLoan p (.inr localByte))⟩
  simp only [readRegions, List.mem_cons] at member
  rcases member with eq | eq | eq | eq | eq | eq | code
  · apply apart
    intro p occupied localByte
    rw [eq, loan] at occupied
    exact queue p ⟨occupied, localByte⟩
  · apply apart
    intro p occupied localByte
    rw [eq, endpointEq] at occupied
    exact slotApart p ⟨embedded slot (by change 32 + 32 ≤ 136; decide) _ occupied, localByte⟩
  · apply apart
    intro p occupied localByte
    rw [eq, len] at occupied
    exact scratchApart p ⟨embedded scratch (by change 6792 + 8 ≤ 65536; decide) _ occupied, localByte⟩
  · apply apart
    intro p occupied localByte
    rw [eq, packet] at occupied
    exact scratchApart p ⟨embedded scratch (by change 6800 + 63 ≤ 65536; decide) _ occupied, localByte⟩
  · rw [eq, ret, stackEq, actionEq]
    exact ⟨fun p occupied localByte => disjoint_slice regionStack (a := 1360) (b := 1424) (x := 64) (y := 8)
        (by change 1360 + 64 ≤ 1488; decide) (by change 1424 + 8 ≤ 1488; decide) (by decide)
        p ⟨localByte, occupied⟩,
      fun p occupied localByte => disjoint_slice regionStack (a := 1296) (b := 1424) (x := 64) (y := 8)
        (by change 1296 + 64 ≤ 1488; decide) (by change 1424 + 8 ≤ 1488; decide) (by decide)
        p ⟨localByte, occupied⟩⟩
  · apply apart
    intro p occupied localByte
    rw [eq, context_slice layout] at occupied
    exact scratchApart p ⟨embedded scratch (by change 16 + 8 ≤ 65536; decide) _ occupied, localByte⟩
  · exact apart (codeApart r ((code_regions pc) ▸ code))

theorem buffer_apart {original child : Cpu} {send : Val} {actual : Nat}
    (layout : SendLayout original child) (pc : child.rip = send)
    (slot : (challengeRegion original).Valid) (scratch : (scratchRegion original).Valid)
    (stackLoan : StackLoan original)
    (loan : Discv5.Action.X86_64.loan child = discv5Region (queueRegion original actual))
    (queueStack : (queueRegion original actual).Disjoint (privateStack original))
    (queueSlot : (queueRegion original actual).Disjoint (challengeRegion original))
    (queueScratch : (queueRegion original actual).Disjoint (scratchRegion original))
    (codeApart : ∀ r ∈ codeRegions send, r.Disjoint (discv5Region (queueRegion original actual))) :
    ∀ r ∈ readRegions child, r.Disjoint (Discv5.Action.X86_64.loan child) := by
  intro r member p readByte queueByte
  rw [loan] at queueByte
  simp only [readRegions, List.mem_cons] at member
  rcases member with endpointEq | len | packet | ret | context | code
  · rw [endpointEq, (send_data_regions layout).1] at readByte
    exact queueSlot p ⟨queueByte, embedded slot (by change 32 + 32 ≤ 136; decide) _ readByte⟩
  · rw [len, (send_data_regions layout).2.1] at readByte
    exact queueScratch p ⟨queueByte, embedded scratch (by change 6792 + 8 ≤ 65536; decide) _ readByte⟩
  · rw [packet, (send_data_regions layout).2.2] at readByte
    exact queueScratch p ⟨queueByte, embedded scratch (by change 6800 + 63 ≤ 65536; decide) _ readByte⟩
  · rw [ret, (send_stack_regions layout).2.2] at readByte
    exact queueStack p ⟨queueByte, embedded (private_stack_valid stackLoan)
      (by change 1424 + 8 ≤ 1488; decide) _ readByte⟩
  · rw [context, context_slice layout] at readByte
    exact queueScratch p ⟨queueByte, embedded scratch (by change 16 + 8 ≤ 65536; decide) _ readByte⟩
  · exact codeApart r ((code_regions pc) ▸ code) p readByte queueByte

structure Grants (original : Cpu) (send : Val) (actual : Nat)
    (g : Discv5.SendPacket.X86_64.Grants) : Prop where
  codeValid : ∀ r ∈ codeRegions send, r.Valid
  codeBelow : 6592 ≤ send.toNat
  code : ∀ r ∈ codeRegions send, ∀ p, r.Contains p → g.executable p ∧ canonical p = true
  localStack : ∀ p, (privateStack original).Contains p →
    g.readable p ∧ g.writable p ∧ canonical p = true
  slot : ∀ p, (challengeRegion original).Contains p → g.readable p ∧ canonical p = true
  scratch : ∀ p, (scratchRegion original).Contains p → g.readable p ∧ canonical p = true
  queue : ∀ p, (queueRegion original actual).Contains p →
    g.readable p ∧ g.writable p ∧ canonical p = true

structure Geometry (original : Cpu) (send : Val) (actual : Nat) : Prop where
  queueStack : (queueRegion original actual).Disjoint (privateStack original)
  slotStack : (challengeRegion original).Disjoint (privateStack original)
  scratchStack : (scratchRegion original).Disjoint (privateStack original)
  codeStack : ∀ r ∈ codeRegions send, r.Disjoint (discv5Region (privateStack original))
  queueSlot : (queueRegion original actual).Disjoint (challengeRegion original)
  queueScratch : (queueRegion original actual).Disjoint (scratchRegion original)
  codeQueue : ∀ r ∈ codeRegions send, r.Disjoint (discv5Region (queueRegion original actual))

theorem entry {original child : Cpu} {send : Val} {actual : Nat}
    {g : Discv5.SendPacket.X86_64.Grants}
    (layout : SendLayout original child) (pc : child.rip = send)
    (exec : child.ms = none) (forward : child.flags.df = false) (loaded : Loaded child send)
    (slot : (challengeRegion original).Valid) (scratch : (scratchRegion original).Valid)
    (stackLoan : StackLoan original) (queueLoan : QueueLoan child actual)
    (loan : Discv5.Action.X86_64.loan child = discv5Region (queueRegion original actual))
    (policy : Grants original send actual g) (geo : Geometry original send actual)
    (resumed : canonical (child.regs.rsp + 8#64) = true)
    (retCan : canonical (continuation child) = true) (retExec : g.executable (continuation child))
    (retStack : ¬ (privateStack original).Contains (continuation child))
    (retQueue : ¬ (queueRegion original actual).Contains (continuation child))
    (retCode : ∀ r ∈ codeRegions send, ¬ r.Contains (continuation child)) :
    Entry g actual child := by
  have stack := normal_stack layout stackLoan
  have code := code_regions pc
  refine ⟨exec, forward, pc.symm ▸ loaded.wrapper, ?_, ?_, ?_, ?_,
    pc.symm ▸ policy.codeBelow, stack.1, stack.2, resumed, retCan, retExec, ?_, ?_, ?_,
    data_valid layout slot scratch stackLoan, ?_, ?_, ?_, queueLoan.valid, queueLoan.capacity,
    queueLoan.fits, queueLoan.aligned, ?_, ?_, ?_⟩
  · rw [pc]; exact loaded.action
  · rw [pc]; exact loaded.zero
  · rw [pc]; exact loaded.copy
  · intro r member; exact policy.codeValid r (code ▸ member)
  · intro r member inside
    simp only [List.mem_cons] at member
    rcases member with rfl | rfl | rfl | inCode
    · exact retStack (stack_inside layout stackLoan _ (.inl inside))
    · exact retStack (stack_inside layout stackLoan _ (.inr inside))
    · rw [loan] at inside
      exact retQueue inside
    · exact retCode r (code ▸ inCode) inside
  · intro r member; exact policy.code r (code ▸ member)
  · intro p inside; exact policy.localStack _ (stack_inside layout stackLoan _ inside)
  · intro r member p present
    rcases read_inside layout slot scratch stackLoan r member p present with h | h | h
    · exact policy.slot _ h
    · exact policy.scratch _ h
    · have rights := policy.localStack _ h
      exact ⟨rights.1, rights.2.2⟩
  · rw [layout.length]; decide
  · rw [layout.context]
    have fits := scratch
    change original.regs.rdi.toNat + 65536 ≤ 2^64 at fits
    omega
  · intro p here
    rw [loan] at here
    exact policy.queue p here
  · exact stacks_apart layout pc slot scratch stackLoan loan geo.queueStack geo.slotStack geo.scratchStack geo.codeStack
  · exact buffer_apart layout pc slot scratch stackLoan loan geo.queueStack geo.queueSlot geo.queueScratch geo.codeQueue

end SendNative
end Discv5.SendWhoareyou.X86_64
