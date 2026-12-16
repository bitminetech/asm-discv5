import Proofs.Discv5PacketEncodeX86_64Preflight

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 34000
set_option maxHeartbeats 3500000

def WriteReady (t : Cpu) (header total : Val) : Prop :=
  t.mem.readSize .q (t.regs.rsp+2344#64) = header ∧
  t.mem.readSize .q (t.regs.rsp+2352#64) = total ∧ t.regs.rcx = total

def Verdict (base : Val) (t : Cpu) (flag n message cap : Val) : Prop :=
  landing (t.rip = sitePC base 146) (t.regs.rax = 1#64) (WriteReady t) flag n message cap

theorem sizing_values (base : Val) (s : Cpu) (message cap : Val) :
    let t := sizingState base s message cap
    WriteReady t (headerSize s) (bytesNeeded s message) ∧
    t.regs.rax = (if 1280#64 < bytesNeeded s message then s.regs.rax else 1#64) := by
  let a := headerState base s
  let b := totalState a message
  let c := limitState base b
  have total : b.regs.rcx = bytesNeeded s message := (total_result a message).1
  have status : b.regs.rax = s.regs.rax := by
    dsimp only [b,totalState]
    split <;> rfl
  have saved : b.mem.readSize .q (b.regs.rsp+2344#64) = headerSize s := by
    obtain ⟨_,_,_,sp,mem⟩ := total_result a message
    change (totalState a message).mem.readSize .q ((totalState a message).regs.rsp+2344#64) = _
    rw [sp,mem]
    exact (header_result base s).2.2.2.2.1
  obtain ⟨_,_,_,last,first,_⟩ := limit_result base b
  have ready : WriteReady c (headerSize s) (bytesNeeded s message) :=
    ⟨first.trans saved,last.trans total,total⟩
  dsimp only [sizingState]
  split
  · exact ⟨ready,status⟩
  · obtain ⟨code,size,_,sp,mem⟩ := capacity_result base c cap
    refine ⟨?_,code⟩
    change WriteReady (capacityState base c cap) _ _
    unfold WriteReady
    rw [size,sp,mem]
    exact ready

theorem preflight_verdict (base : Val) (s : Cpu) (n message cap : Val)
    (data : Preflight base s n message cap)
    (pc : (preflightState base s n message cap).rip = sitePC base (preflightSite s.regs.r15 n message cap)) :
    Verdict base (preflightState base s n message cap) (s.regs.r15) n message cap := by
  let t := authState base s n
  unfold Verdict preflightState landing
  unfold preflightState preflightSite landing at pc
  cases accepted : authWord (s.regs.r15) n with
  | none => rw [accepted] at pc; exact pc
  | some len =>
    have size : t.regs.rcx = len := auth_value base s n data.initial accepted
    have hdr : headerSize t = len+39#64 := by unfold headerSize; rw [size]
    have code : t.regs.r15 = s.regs.r15 :=
      (auth_preserves base s n).2.2.2.2.2.2.2
    have need : bytesNeeded t message = wireTotal (s.regs.r15) (len+39#64) message := by
      unfold bytesNeeded
      rw [code,hdr]
    obtain ⟨ready,status⟩ := sizing_values base t message cap
    rw [hdr,need] at ready
    rw [need] at status
    dsimp only
    split
    · rename_i tooLong
      simp only [accepted,if_pos tooLong] at pc
      exact pc
    · rename_i fits
      rw [if_neg fits] at status
      split
      · exact status
      · split
        · exact status
        · exact ready

end Discv5.PacketEncode.X86_64
