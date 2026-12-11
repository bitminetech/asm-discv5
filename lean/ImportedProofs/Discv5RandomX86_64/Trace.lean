import ImportedProofs.Discv5RandomX86_64.Bytes

namespace Discv5.Random.X86_64
open X86 Crypto.X86_64 Crypto.Baseline
open Discv5.Reseed.X86_64 (locals restore)
open Discv5.Copy.X86_64 (copyBytes)
set_option maxRecDepth 32768
set_option maxHeartbeats 6000000

def remaining (s : Cpu) : Nat := (s.regs.get .r12).toNat

theorem init_loop {base sha d authority s} (entry : Entry base sha d s authority) :
    LoopAt base s (run prologue s) 0 := by
  obtain ⟨live,pc,sp,state,dest,count,_⟩ := prologue_result s entry.live
  refine ⟨live,pc.trans (by rw [entry.ip]),sp,state,?_,?_,(prologue_forward s entry.live).trans entry.forward⟩
  · rw [dest]; change s.regs.get .rsi = s.regs.get .rsi + 0#64
    simp
  · rw [count]; rfl

def publicChild (base sha : Val) (orig : Cpu) : Cpu :=
  childEntry base sha (run prologue orig)

def publicDigest (base sha : Val) (orig : Cpu) : List Event :=
  callEvents sha (publicChild base sha orig) (message (run prologue orig))

def publicTransfer (base : Val) (orig : Cpu) (consumed n : Nat) : List Event :=
  clampSites.map (Site.event base) ++
    repeatEvents (base + 158#64) ((output orig).base + BitVec.ofNat 64 consumed)
      (locals orig + 64#64) (min n 32) ++
    [(base + 158#64,copyBytes,[])] ++ backs.map (Site.event base)

def publicLoop (base sha : Val) (orig : Cpu) (consumed remaining : Nat) : List Event :=
  if _positive : remaining = 0 then tests.map (Site.event base)
  else
    let n := min remaining 32
    iterationPrefix base sha (orig.regs.get .rdi) (locals orig) ++
      (publicDigest base sha orig ++ (publicTransfer base orig consumed remaining ++
        publicLoop base sha orig (consumed+n) (remaining-n)))
termination_by remaining
decreasing_by
  exact Reference.chunk_decreases _ (Nat.pos_of_ne_zero _positive)

def publicTrace (base sha : Val) (orig : Cpu) : List Event :=
  (prologueSites (locals orig)).map (Site.event base) ++
    (publicLoop base sha orig 0 (output orig).bytes ++ (restoreSites (locals orig)).map (Site.event base))

structure PublicInputs (left right : Cpu) : Prop where
  state : left.regs.get .rdi = right.regs.get .rdi
  output : left.regs.get .rsi = right.regs.get .rsi
  length : left.regs.get .rdx = right.regs.get .rdx
  stack : left.regs.get .rsp = right.regs.get .rsp
  returnWord : left.mem.readSize .q (left.regs.get .rsp) = right.mem.readSize .q (right.regs.get .rsp)

theorem child_context {base sha left right}
    (ll : left.ms = none) (rl : right.ms = none) (same : stack left = stack right) :
    SameContext (childEntry base sha left) (childEntry base sha right) (message left) (message right) := by
  obtain ⟨_,_,lsp,lin,lout⟩ := child_regs base sha left ll
  obtain ⟨_,_,rsp,rin,rout⟩ := child_regs base sha right rl
  refine ⟨by rw [lin,rin,same],by rw [lout,rout,same],by rw [lsp,rsp,same],?_,rfl,?_⟩
  · rw [lsp,rsp,child_return,child_return]
  · rw [message_size,message_size]

theorem public_same {base sha dl dr al ar l r}
    (le : Entry base sha dl l al) (re : Entry base sha dr r ar) (agree : PublicInputs l r) :
    publicTrace base sha l = publicTrace base sha r := by
  have frames : locals l = locals r := by simp [locals,agree.stack]
  have l0 := init_loop le
  have r0 := init_loop re
  have sp : stack (run prologue l) = stack (run prologue r) := l0.stackAt.trans (frames.trans r0.stackAt.symm)
  have child : publicDigest base sha l = publicDigest base sha r := by
    unfold publicDigest publicChild
    exact same_call_events (child_context l0.live r0.live sp)
  have out : output l = output r := by simp [output,agree.output,agree.length]
  have sameLoop (consumed n : Nat) : publicLoop base sha l consumed n = publicLoop base sha r consumed n := by
    induction n using Nat.strong_induction_on generalizing consumed with
    | h n ih =>
      rw [publicLoop,publicLoop]
      by_cases zero : n = 0
      · simp only [dif_pos zero]
      · simp only [dif_neg zero]
        rw [← frames,← agree.state,← child]
        unfold publicTransfer
        rw [← out,← frames]
        rw [ih (n-min n 32) (Reference.chunk_decreases n (Nat.pos_of_ne_zero zero))]
  simp only [publicTrace,frames,out,sameLoop]

theorem Iteration.public {base sha d authority orig s digest next consumed events}
    (entry : Entry base sha d orig authority) (loop : LoopAt base orig s consumed)
    (iter : Iteration base sha d authority orig s digest next consumed events) :
    events = publicDigest base sha orig ∧
      transferTrace base digest = publicTransfer base orig consumed (remaining s) := by
  have target : canonical (s.rip + 145#64) = true := by
    rw [loop.pc,BitVec.add_assoc]
    exact public_pc entry 168 (by decide)
  have branch := test_result s loop.live target
  have live : (testResult s).ms = none := by rw [branch]; exact loop.live
  have sp : stack (testResult s) = locals orig := by rw [branch]; exact loop.stackAt
  have regs : (testResult s).regs = s.regs := by rw [branch]; rfl
  have init := init_loop entry
  have shape := child_context (base := base) (sha := sha) live init.live (sp.trans init.stackAt.symm)
  refine ⟨iter.child.publicTrace.trans (same_call_events shape),?_⟩
  obtain ⟨dLive,_,dSp,_,dDst,dSize,_⟩ := sha_regs live iter.child.result
  obtain ⟨_,_,_,_,_,_,rDst,rSrc,_⟩ := clamped_state digest dLive
  have dest : (clamped digest).regs.rdi = (output orig).base + BitVec.ofNat 64 consumed :=
    rDst.trans (dDst.trans (congrArg (fun r : Regs => r.get .rbp) regs |>.trans loop.dst))
  have source : (clamped digest).regs.rsi = locals orig + 64#64 := by
    change (clamped digest).regs.get .rsi = _
    rw [rSrc,dSp,sp]
  unfold transferTrace publicTransfer chunk remaining
  rw [dest,source,dSize,regs]

end Discv5.Random.X86_64
