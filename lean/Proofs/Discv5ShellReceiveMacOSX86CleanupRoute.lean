import Proofs.Discv5ShellReceiveMacOSX86CleanupEntry

namespace Discv5.ShellReceive.MacOS.X86_64

open X86
open Discv5.Bucket.X86_64 (spillAddress continuation read_word_unchanged writeN_outside)
open Discv5.Action.X86_64 (Access)
open Discv5.ShellReceive.MacOS.Imports (Image intelImages)
open Discv5.ShellReceive.MacOSQueue (Queue CancelState)
open Discv5.ShellReceive (ReceiveRequest DescriptorTable Owns validError)

set_option maxRecDepth 5000
set_option maxHeartbeats 2400000

namespace Cleanup

open Timer

variable {s u v w : Cpu} {exports : String → Val} {process : ProcessView}
    {m n o : Mem} {pc : Nat} {op : Service}


open Discv5.ShellReceive.X86_64.Linux (EventImage)
open Discv5.ShellReceive.MacOSQueue (Ownership Fresh reserve)
variable {api : Val} {rights : Clock.Rights} {req : ReceiveRequest} {c : ClockReply}
  {due : Nat} {old : CancelState} {r : QueueOutput} {q : Queue}

variable {origin : Nat} {reg : Registration origin due}

variable {bitmap : Val}

variable {base stop : Val}


theorem route (h : Point base exports u 922) (a : Code base stop) :
    ∃ tr v, tr.length = 2 ∧ Segment base stop u tr v ∧
      Point base exports v (if u.regs.rax = 0 then 937 else 927) ∧
      Saved u v ∧ v.regs = u.regs ∧ v.mem = u.mem := by
  have test := h.retire a 190 (by decide +kernel)
    ⟨.bin .test .q (.reg .rax) (.reg .rax),3⟩ (by decide +kernel)
  rw [test_retired _ _ _ _ h.live] at test
  let x := testRet u .q .rax 3
  have p : Point base exports x 925 := by
    refine ⟨h.live,h.image,h.imports,?_⟩
    change u.rip+3 = _
    rw [h.site,BitVec.add_assoc];rfl
  have branch := p.retire a 191 (by decide +kernel) ⟨.jcc .e 10,2⟩ (by decide +kernel)
  have dest : x.rip+2#64+10 = base+937 := by rw [p.site,BitVec.add_assoc,BitVec.add_assoc];rfl
  have next : x.rip+2#64 = base+927 := by rw [p.site,BitVec.add_assoc];rfl
  have cond : Cc.e.eval x.flags = decide (u.regs.rax = 0) := by
    have full (v : Val) : Value.trunc .q v = v := BitVec.and_allOnes
    simp [x,testRet,Regs.get,Cc.eval,Flags.logic,Flags.fromResult,Value.isZero,full]
    by_cases zero : u.regs.rax = 0#64 <;> simp [zero]
  rw [step_jcc (s := x) (len := 2) .e 10 p.live (by intro;rw [dest];exact a.closePC),cond,dest,next] at branch
  by_cases zero : u.regs.rax = 0
  · rw [if_pos zero]
    simp only [zero,decide_true,if_true] at branch
    exact ⟨_,_,rfl,test.append branch,⟨p.live,p.image,p.imports,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩
  · rw [if_neg zero]
    simp only [decide_eq_true_eq,if_neg zero] at branch
    exact ⟨_,_,rfl,test.append branch,⟨p.live,p.image,p.imports,rfl⟩,
      ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩,rfl,rfl⟩

def descriptor (u : Cpu) := UInt32.ofBitVec (u.regs.rdi.truncate 32)

theorem descriptor_low (v : Val) :
    (Value.trunc .d v).truncate 32 = v.truncate 32 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have mask : ∀ j : Fin 32, (0xffffffff#64).getLsbD j.val = true := by decide +kernel
  change ((v &&& 0xffffffff#64).setWidth 32).getLsbD i = (v.setWidth 32).getLsbD i
  rw [BitVec.getLsbD_setWidth,BitVec.getLsbD_setWidth,BitVec.getLsbD_and,mask ⟨i,hi⟩,Bool.and_true]

theorem dispatch (h : Point base exports u 916) (a : Code base stop)
    (ptr : u.mem.readSize .q (u.regs.rdi+48) = bitmap)
    (fd : u.mem.readSize .d u.regs.rdi = q.fd.toBitVec) :
    ∃ tr v, tr.length = 4 ∧ Segment base stop u tr v ∧
      Point base exports v (if bitmap = 0 then 937 else 927) ∧
      Saved u v ∧ v.regs.rsp = u.regs.rsp ∧ v.mem = u.mem ∧ v.regs.rax = bitmap ∧
      descriptor v = q.fd.toUInt32 := by
  obtain ⟨pre,k,body,point,kept,sptr,mem,val,arg⟩ := parcel h a
  obtain ⟨tail,v,n,branch,post,saved,regs,same⟩ := route point a
  rw [val,ptr] at post
  exact ⟨_,v,by simp [k,n],body.append branch,post,kept.trans saved,
    by rw [regs,sptr],same.trans mem,by rw [regs,val,ptr],
    by rw [descriptor,regs,arg,fd,descriptor_low];rfl⟩

end Cleanup

end Discv5.ShellReceive.MacOS.X86_64
