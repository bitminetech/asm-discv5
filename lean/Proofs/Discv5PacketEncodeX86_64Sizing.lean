import Proofs.Discv5PacketEncodeX86_64Capacity
import Models.Discv5PacketEncodeLanding

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 44000
set_option maxHeartbeats 3500000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

def Apart (addr slot : Val) :=
  ∀ i < 8, ∀ j < 8, addr + BitVec.ofNat 64 i ≠ slot + BitVec.ofNat 64 j

theorem word_outside {addr slot : Val} (apart : Apart addr slot) (m : Mem) (v : Val) :
    (m.writeSize .q slot v).readSize .q addr = m.readSize .q addr := by
  apply Discv5.Bucket.X86_64.read_word_unchanged
  intro i hi
  exact Discv5.Bucket.X86_64.writeN_outside _ _ _ _ _ (apart i hi)

structure Scratch (base stack msg out : Val) : Prop where
  first : SeparateWord base (stack+2344#64)
  second : SeparateWord base (stack+2352#64)
  count : Apart (msg+16#64) (stack+2344#64)
  capacity1 : Apart out (stack+2344#64)
  capacity2 : Apart out (stack+2352#64)

def bytesNeeded (s : Cpu) (message : Val) := wireTotal (s.regs.r15) (headerSize s) message

def sizingState (base : Val) (s : Cpu) (message cap : Val) :=
  let u := limitState base (totalState (headerState base s) message)
  if 1280#64 < bytesNeeded s message then u else capacityState base u cap

def sizingTrace (base : Val) (s : Cpu) (message cap : Val) :=
  let a := headerState base s
  let b := totalState a message
  let c := limitState base b
  let first := headerTrace s ++ (totalTrace a message ++ limitTrace b)
  if 1280#64 < bytesNeeded s message then first else first ++ capacityTrace base c cap

def sizingSite (total cap : Val) : Site :=
  if 1280#64 < total then 146 else capacitySite cap total

theorem sizing_path (rel : Relocations base p calls) (start : Cursor base calls 25 s)
    {message cap : Val}
    (canon : ∀ i, canonical (sitePC base i) = true)
    (scratch : Scratch base s.regs.rsp s.regs.r13 s.regs.r14)
    (loadMsg : s.regs.r15 ≠ 1#64 → s.mem.readSize .q (s.regs.r13+16#64) = message)
    (loadCap : s.mem.readSize .q s.regs.r14 = cap) :
    Path base s (sizingTrace base s message cap) (sizingState base s message cap) ∧
    Cursor base calls (sizingSite (bytesNeeded s message) cap) (sizingState base s message cap) := by
  let a := headerState base s
  let b := totalState a message
  let c := limitState base b
  obtain ⟨ha,ca⟩ := header_path rel start canon scratch.first
  have load : a.regs.r15 ≠ 1#64 → a.mem.readSize .q (a.regs.r13+16#64) = message := by
    intro ne
    exact (word_outside scratch.count s.mem (headerSize s)).trans (loadMsg ne)
  obtain ⟨hb,cb⟩ := total_path rel ca load
  have stack : b.regs.rsp = s.regs.rsp := (total_result a message).2.2.2.1
  have free : SeparateWord base (b.regs.rsp+2352#64) := by rw [stack]; exact scratch.second
  obtain ⟨hc,cc⟩ := limit_path rel cb canon free
  have same : c.regs.r14 = s.regs.r14 := (total_result a message).2.1
  have memory : c.mem = (s.mem.writeSize .q (s.regs.rsp+2344#64) (headerSize s)).writeSize .q
      (s.regs.rsp+2352#64) b.regs.rcx := by
    change b.mem.writeSize .q (b.regs.rsp+2352#64) b.regs.rcx = _
    rw [stack,show b.mem = a.mem from (total_result a message).2.2.2.2]; rfl
  have current : c.mem.readSize .q c.regs.r14 = cap := by
    rw [same,memory,word_outside scratch.capacity2,word_outside scratch.capacity1,loadCap]
  have total : b.regs.rcx = bytesNeeded s message := (total_result a message).1
  change Cursor base calls (if 1280#64 < b.regs.rcx then 146 else 35) c at cc
  rw [total] at cc
  by_cases tooLong : 1280#64 < bytesNeeded s message
  · simp only [sizingTrace,sizingState,sizingSite,if_pos tooLong] at cc ⊢
    exact ⟨ha.append (hb.append hc),cc⟩
  simp only [sizingTrace,sizingState,sizingSite,if_neg tooLong] at cc ⊢
  obtain ⟨hd,cd⟩ := capacity_path rel cc (canon _) current
  rw [show c.regs.rcx = bytesNeeded s message from total] at cd
  exact ⟨(ha.append (hb.append hc)).append hd,cd⟩

end Discv5.PacketEncode.X86_64
