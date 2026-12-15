import Proofs.Discv5ShellReceiveMacOSX86SelectBlocks

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}

variable {bitmap : Val}

variable {poll : PairPollResult due origin} {socket flags : BitVec 16}


open Discv5.ShellReceive (Event)
variable {event : Event}

open Discv5.Zero.X86_64 (Grants)
open Discv5.ShellReceive (received)
variable {g : Grants} {table : DescriptorTable}

variable {p x y : Val} {size : Nat}


def high (x y : Val) := BitVec.ofNat 64 (max x.toNat y.toNat)
def allocRequest (x y : Val) : NativeRequest := .allocate (BitVec.ofNat 64 (selectWords x.toNat y.toNat)) 4

theorem trunc_fd {x : Val} (h : x.toNat < 2^31) : Value.trunc .d x = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [Value.trunc,Size.mask,BitVec.toNat_and]
  change x.toNat &&& (2^32-1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod,Nat.mod_eq_of_lt (by omega)]

theorem high_eq (b : PairBounds x y size) :
    (if (Value.trunc .d x).ult (Value.trunc .d y) then Value.trunc .d y else Value.trunc .d x) =
      high x y := by
  rw [trunc_fd (Nat.lt_trans b.socket b.limit),trunc_fd (Nat.lt_trans b.queue b.limit)]
  unfold high BitVec.ult
  split
  · rename_i h
    rw [Nat.max_eq_right (Nat.le_of_lt (of_decide_eq_true h)),BitVec.ofNat_toNat];rfl
  · rename_i h
    rw [Nat.max_eq_left (Nat.le_of_not_gt (by simpa using h)),BitVec.ofNat_toNat];rfl

theorem high_nat (x y : Val) : (high x y).toNat = max x.toNat y.toNat := by
  rw [high,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega : max x.toNat y.toNat < 2^64)]

theorem word_count (x y : Val) :
    (high x y).ushiftRight 5 + 1 = BitVec.ofNat 64 (selectWords x.toNat y.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_add,BitVec.ushiftRight_eq,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    high_nat,BitVec.toNat_ofNat]
  rfl

theorem allocate_args (a : Layout s process) (h : At s exports u 438)
    (fd : u.mem.readSize .d (sp s+152) = x) (queue : u.mem.readSize .d (sp s+160) = y)
    (b : PairBounds x y size) :
    ∃ tr v, tr.length = 7 ∧ Segment s.rip (continuation s) u tr v ∧ At s exports v 476 ∧
      v.mem = u.mem ∧ v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧
      v.regs.r15 = high x y ∧ stackRequest .allocateSet v = allocRequest x y := by
  obtain ⟨tr,k,run⟩ := (allocate_block h).run a.outside
  have eff := select_allocation u h.live
  dsimp only at eff
  rw [show u.regs.rsp = sp s from h.stack,fd,queue,high_eq b,word_count] at eff
  obtain ⟨dest,mem,tick,count,bytes⟩ := eff
  obtain ⟨live,df,stack,socket,event,err,ready⟩ := alloc_frame u h.live
  have f : Pure u (allocArgs u) 38 (allocArgs u).regs := ⟨live,df,mem,dest,rfl⟩
  refine ⟨tr,_,k,run,f.advance h stack socket event,mem,err,ready,tick,?_⟩
  simp only [stackRequest,request,count,bytes,allocRequest]

def SelectEnter (s u : Cpu) (exports : String → Val) (p : ProcessView) (old : CancelState)
    (guard : NativeVolatile) (tr : List Access) (v : Cpu) :=
  ∃ front w tail, tr = front ++ tail ∧ DisableSet s u exports p old guard front w ∧
    Segment s.rip (continuation s) w tail v

theorem select_enter (a : Layout s process) (h : At s exports u 429)
    (held : Held s process old q 0 u.mem) (fd : u.mem.readSize .d (sp s+152) = x)
    (b : PairBounds x q.fd.toBitVec size) (guard : NativeVolatile) :
    ∃ tr v, SelectEnter s u exports process old guard tr v ∧ tr.length = 11 ∧
      At s exports v 476 ∧ Held s process old q 0 v.mem ∧ v.mem = pushed s 433 u.mem ∧
      v.regs.r13 = u.regs.r13 ∧ v.regs.r14 = u.regs.r14 ∧ v.regs.r15 = high x q.fd.toBitVec ∧
      stackRequest .allocateSet v = allocRequest x q.fd.toBitVec := by
  obtain ⟨front,w,call,k,point,keep,mem,e,f⟩ := mask_set a h held guard
  have word : w.mem.readSize .d (sp s+152) = x := by
    rw [mem]; exact ((Field.refl s 152 4 _).push 433 (by decide)).dword.trans fd
  obtain ⟨tail,v,j,run,post,same,err,ready,tick,args⟩ := allocate_args a point word keep.fd b
  exact ⟨_,v,⟨front,w,tail,rfl,call,run⟩,by simp [k,j],post,by rw [same];exact keep,
    same.trans mem,err.trans e,ready.trans f,tick,args⟩

end Timer

end Discv5.ShellReceive.MacOS.X86_64
