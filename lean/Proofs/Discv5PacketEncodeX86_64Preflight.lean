import Proofs.Discv5PacketEncodeX86_64Sizing

namespace Discv5.PacketEncode.X86_64
open X86

set_option maxRecDepth 36000
set_option maxHeartbeats 3500000

variable {base : Val} {p : Children} {calls : CallWords} {s : Cpu}

def preflightSite (flag n message cap : Val) : Site :=
  landing 146 147 (fun _ _ => 41) flag n message cap

def preflightState (base : Val) (s : Cpu) (n message cap : Val) :=
  let t := authState base s n
  match authWord (s.regs.r15) n with
  | none => t
  | some _ => sizingState base t message cap

def preflightTrace (base : Val) (s : Cpu) (n message cap : Val) :=
  let first := authTrace base s n
  match authWord (s.regs.r15) n with
  | none => first
  | some _ => first ++ sizingTrace base (authState base s n) message cap

structure Preflight (base : Val) (s : Cpu) (n message cap : Val) : Prop where
  initial : s.regs.rcx = 32#64
  canon : ∀ i, canonical (sitePC base i) = true
  scratch : Scratch base s.regs.rsp s.regs.r13 s.regs.r14
  loadCount : s.regs.r15 = 2#64 → s.mem.readSize .q (s.regs.rbx+216#64) = n
  loadMsg : s.regs.r15 ≠ 1#64 → s.mem.readSize .q (s.regs.r13+16#64) = message
  loadCap : s.mem.readSize .q s.regs.r14 = cap

theorem preflight_path (rel : Relocations base p calls) (start : Cursor base calls 14 s)
    {n message cap : Val} (data : Preflight base s n message cap) :
    Path base s (preflightTrace base s n message cap) (preflightState base s n message cap) ∧
    Cursor base calls (preflightSite (s.regs.r15) n message cap) (preflightState base s n message cap) := by
  let t := authState base s n
  obtain ⟨first,cursor⟩ := auth_path rel start data.canon data.loadCount
  cases accepted : authWord (s.regs.r15) n with
  | none =>
    simp only [preflightTrace,preflightState,preflightSite,landing,accepted] at cursor ⊢
    exact ⟨first,cursor⟩
  | some len =>
    rw [accepted] at cursor
    have ready : Cursor base calls 25 t := cursor
    have size : t.regs.rcx = len := auth_value base s n data.initial accepted
    obtain ⟨mem,sp,_,_,_,msg,out,code⟩ := auth_preserves base s n
    have scratch : Scratch base t.regs.rsp t.regs.r13 t.regs.r14 := by
      unfold t; rw [sp,msg,out]; exact data.scratch
    have lm : t.regs.r15 ≠ 1#64 → t.mem.readSize .q (t.regs.r13+16#64) = message := by
      unfold t; rw [code,mem,msg]; exact data.loadMsg
    have lc : t.mem.readSize .q t.regs.r14 = cap := by
      unfold t; rw [mem,out]; exact data.loadCap
    obtain ⟨body,last⟩ := sizing_path rel ready data.canon scratch lm lc
    have eq : bytesNeeded t message = wireTotal (s.regs.r15) (len+39#64) message := by
      unfold bytesNeeded headerSize
      rw [size,show t.regs.r15 = s.regs.r15 from code]
    rw [eq] at last
    simp only [preflightTrace,preflightState,preflightSite,landing,accepted]
    exact ⟨first.append body,last⟩

end Discv5.PacketEncode.X86_64
