import ImportedProofs.Secp256k1Sign.JoinedX86_64

namespace Discv5.IDSign.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope CallAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.P256.PointLoad.X86_64 (parentTrace parent_trace_length)
open Crypto.X86_64 (Environment Event)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Discv5.IDVerify.X86_64.CallerABI (returnPC leave)
open Discv5.IDVerify.X86_64 (digestSetup)
open Discv5.Imported.Secp256k1Sign.Supplier (status)
set_option maxHeartbeats 5500000
set_option maxRecDepth 30000
attribute [local irreducible] IDSign.reference Crypto.Secp256k1.Sign.reference

open Crypto.X86_64.SHA (stablePlatform)

theorem shared_schedule {layout : LinkLayout} {p q b d : Val} {x y : Input}
    {s t : Cpu} {l : Nested false .linux b} {r : Nested false .linux d}
    {one two : BorrowScope} (a : Launch layout p s x l) (z : Launch layout q t y r)
    (loan : Loan l one) (loan' : Loan r two) (k j : Nat)
    (left : Environment one) (right : Environment two)
    (start : p = q) (target : b = d) (stack : s.regs.get .rsp = t.regs.get .rsp)
    (key : s.regs.get .rbx = t.regs.get .rbx) (dst : s.regs.get .r15 = t.regs.get .r15)
    (release : status (reference x) = status (reference y)) :
    ∃ u v events, Scheduled l left k events u ∧ Scheduled r right j events v ∧
      u.regs.get .rax = v.regs.get .rax := by
  subst q d
  obtain ⟨u,v,events,run,run',_,_,eq⟩ :=
    launch_pair a z loan loan' k j left right stack key dst release
  exact ⟨u,v,events,run,run',eq⟩

variable {layout : LinkLayout} {s t : Cpu} {oa ob : BorrowScope}
    {a b digest a' b' digest' : Authority}
    {sha keccak : Val} {shaWord keccakWord : UInt32}

theorem Resources.public
    (l : Resources oa layout s a b digest sha keccak shaWord keccakWord)
    (r : Resources ob layout t a' b' digest' sha keccak shaWord keccakWord)
    (left : Environment oa) (right : Environment ob) (k j : Nat)
    (same : PublicInput s t) (release : status (reference (inputs s)) = status (reference (inputs t))) :
    ∃ trace finalA finalB,
      Execution left layout a b sha keccak shaWord keccakWord k s finalA trace ∧
      Execution right layout a' b' sha keccak shaWord keccakWord j t finalB trace ∧
      Post oa s finalA ∧ stablePlatform finalA = stablePlatform s ∧
      Post ob t finalB ∧ stablePlatform finalB = stablePlatform t := by
  obtain ⟨td,tc,te,tf,_,_,_,before,prior,one⟩ := l.prefix left k
  obtain ⟨ud,uc,ue,uf,_,_,_,after,later,two⟩ := r.prefix right j
  obtain ⟨copies,first,second⟩ := paired_copies one.first one.second one.third one.fourth
    two.first two.second two.third two.fourth l.sign.rights r.sign.rights one.live two.live same rfl rfl
  obtain ⟨next,tr,c,call⟩ := one.enter l.sign
  obtain ⟨next',tr',d,call'⟩ := two.enter r.sign
  have digestEq := call.digest.same_trace call'.digest one.digest_call two.digest_call same same.pc
    (one.fourth.result.pc.trans ((congrArg Piece.destination.next same.pc).trans two.fourth.result.pc.symm))
    one.fourth.result.live two.fourth.result.live
  obtain ⟨_,sp,key,dst⟩ := one.ready l.sign.entry l.sign.held
  obtain ⟨_,sp',key',dst'⟩ := two.ready r.sign.entry r.sign.held
  have stack : prior.regs.get .rsp = later.regs.get .rsp := by rw [sp,sp',same.stack]
  have issueEq := issue_public (layout := layout) one.hash.pc
    (two.hash.pc.trans (congrArg (· + 123#64) same.pc.symm)) stack one.hash.live two.hash.live
  have launch : Launch layout s.rip prior (inputs s) c := call.issued
  have launch' : Launch layout t.rip later (inputs t) d := call'.issued
  obtain ⟨u,v,events,run,run',eq⟩ := shared_schedule launch launch' call.loan call'.loan
    (bodyTick layout prior next) (bodyTick layout later next') left right same.pc (by rw [same.pc])
    stack (by rw [key,key',same.keyAddress]) (by rw [dst,dst',same.outputAddress]) release
  have pc := run.2.1.pc.trans call.issued.link
  have pc' := run'.2.1.pc.trans call'.issued.link
  have tail := exit_public (pc.trans ((congrArg (· + 142#64) same.pc).trans pc'.symm))
    (by rw [run.2.1.stack,run'.2.1.stack,call.site.sp,call'.site.sp,same.stack])
    run.2.1.live run'.2.1.live eq (by rw [pc,BitVec.add_assoc]; exact l.sign.exit)
  obtain ⟨finalA,pathA,resultA,abiA⟩ := one.complete call l.sign l.tail l.copies.wrapper first run
  obtain ⟨finalB,pathB,resultB,abiB⟩ := two.complete call' r.sign r.tail r.copies.wrapper second run'
  refine ⟨_,finalA,finalB,pathA,?_,resultA,abiA,resultB,abiB⟩
  unfold fullTrace
  rw [digestEq,issueEq,tail]
  exact pathB

end Discv5.IDSign.X86_64
