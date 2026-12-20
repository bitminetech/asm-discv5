import ImportedProofs.Secp256k1Sign.RecordCandidate
import ImportedProofs.Secp256k1Sign.RecordSealRISCV64

namespace Discv5.RecordBuild.RISCV64
open Discv5.Baseline (Address)
set_option maxRecDepth 35000
set_option maxHeartbeats 6000000
attribute [local irreducible] wire reference signature

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Copy.RISCV64 (Placement link pointer sourcePointer output count)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState applyHistory projectedCPU projected_reg
  projected_registers applyHistory_view NativeEffects)

variable {base state work : Address} {s : CPU} {x : Input} {sk : Vector UInt8 32}
  {sig : ByteArray} {initial : Memory} {l : LinkLayout} {layout : TranslatedMemory} {p : Placement}
  {m t : RegisterMachine} {plan : Policy layout p} {tick : Nat} {bs : Bytes} {events : List Copy.RISCV64.Access}

theorem Transfer.resume (done : Transfer layout p base m t s.mem bs events plan tick)
    (view : VirtualState layout m s) {after : Memory} (ram : layout.Agrees t after) :
    let cpu := projectedCPU t after
    let out := applyHistory (during plan tick events.length).reverse t
    VirtualState layout out cpu ∧ NativeEffects m out ∧ SystemRegistersAgree m t ∧
      cpu.pc = link m ∧ cpu.reg 2 = s.reg 2 ∧ cpu.reg 9 = s.reg 9 ∧ cpu.reg 18 = s.reg 18 ∧
      cpu.reg 10 = pointer m + BitVec.ofNat 64 bs.length := by
  have serial : VirtualState layout t (projectedCPU t after) :=
    ⟨projected_registers done.admitted done.call view.regs after,ram⟩
  have k := done.kept
  have effects : NativeEffects m t := ⟨k.effects,k.tags,k.choice,k.counter⟩
  refine ⟨applyHistory_view _ serial,effects.trans (history_effects (p := p) _ t),?_,?_,
    retained_reg view.regs ?_,retained_reg view.regs ?_,retained_reg view.regs ?_,?_⟩
  · intro r outside
    apply k.protectedRegisters
    cases r <;> first | rfl | exact False.elim (by revert outside;decide)
  · change (t.regs.get? .PC).getD 0 = _
    rw [done.pc];rfl
  · exact congrArg (Option.map id) (k.protectedRegisters .x2 rfl)
  · exact congrArg (Option.map id) (k.protectedRegisters .x9 rfl)
  · exact congrArg (Option.map id) (k.protectedRegisters .x18 rfl)
  · rw [projected_reg,show readGpr t 10 = (t.regs.get? .x10).map id from rfl,done.next];rfl

theorem final_guard (c : Candidate initial s.mem state work x sk sig)
    (code : CallerCode l s) (pc : s.pc = linkedAddress l + 0xd8)
    (cursor : s.reg 10 = s.reg 2 + 1920 + BitVec.ofNat 64 (wire x sig).length) :
    let u := execute recordGuard s
    LogicalLocalPath l (linkedAddress l) s (slice l 69 5) u ∧
    u.mem = s.mem ∧ u.reg 2 = s.reg 2 ∧ u.reg 9 = s.reg 9 ∧
    ((300 < (wire x sig).length ∧ u.pc = linkedAddress l + 0xfa ∧
        EndResult initial u.mem state (u.reg 10) x sk) ∨
     ((wire x sig).length ≤ 300 ∧ u.pc = linkedAddress l + 0xea ∧
        u.reg 12 = BitVec.ofNat 64 (wire x sig).length)) := by
  have bound := c.extent
  obtain ⟨path,ip,mem,sp,ptr,rc,len⟩ := record_guard code pc (by omega) cursor
  refine ⟨path,mem,sp,ptr,?_⟩
  split at ip
  · rename_i big
    exact .inl ⟨big,ip,rc.symm ▸ c.decline big mem⟩
  · rename_i fit
    exact .inr ⟨Nat.le_of_not_gt fit,ip,len⟩

def successOps : List (Nat × StepOp) := [(0xf8,ordinary ⟨.addi 10 0 0,2⟩)]

theorem success_step (code : CallerCode l s) (pc : s.pc = linkedAddress l + 0xf8) :
    let u := execute successOps s
    LogicalLocalPath l (linkedAddress l) s (slice l 78 1) u ∧ u.pc = linkedAddress l + 0xfa ∧
      u.mem = s.mem ∧ u.reg 2 = s.reg 2 ∧ u.reg 10 = 0 := by
  have proj : (slice l 78 1).map projectAt = successOps.map expectedAt := by cases l <;> rfl
  refine ⟨follow_slice code proj ⟨pc,.inl rfl,trivial⟩,?_,rfl,?_,?_⟩
  · change s.pc + 2 = _
    rw [pc,BitVec.add_assoc];rfl
  · change ((s.advance 2).put 10 (s.reg 0 + 0)).reg 2 = _
    simp [CPU.put,CPU.reg,CPU.advance]
  · change ((s.advance 2).put 10 (s.reg 0 + 0)).reg 10 = _
    simp [CPU.put,CPU.reg,CPU.advance]

structure PublishArgs (l : LinkLayout) (s u : CPU) (state work : Address) (bs : Bytes) : Prop where
  store : u.mem = s.mem.write64 (state + 184) (BitVec.ofNat 64 bs.length)
  back : u.reg 1 = linkedAddress l + 0xf8
  top : u.reg 2 = s.reg 2
  dst : u.reg 10 = state + 192
  src : u.reg 11 = work + 1808
  count : u.reg 12 = BitVec.ofNat 64 bs.length
  pc : u.pc = linkedAddress l + relative l .publish

theorem jump_publish {u : CPU}
    (call : u.pc = linkedAddress l + BitVec.ofNat 64 (callSite l .publish).offset)
    (store : u.mem = s.mem.write64 (state + 184) (BitVec.ofNat 64 bs.length))
    (top : u.reg 2 = s.reg 2) (dst : u.reg 10 = state + 192) (src : u.reg 11 = work + 1808)
    (len : u.reg 12 = BitVec.ofNat 64 bs.length) :
    PublishArgs l s (entryState .publish l (linkedAddress l) u) state work bs := by
  have ip : u.pc = linkedAddress l + 0xf4 := call
  constructor
  · simp [entryState,CPU.put,store]
  all_goals simp (config := {decide := true}) [entryState,CPU.reg,CPU.put,CPU.advance,ip,BitVec.add_assoc]
    at top dst src len ⊢
  all_goals assumption

attribute [local irreducible] execute entryState

theorem publish_setup (c : Candidate initial s.mem state work x sk sig)
    (code : CallerCode l s) (pc : s.pc = linkedAddress l + 0xd8)
    (cursor : s.reg 10 = s.reg 2 + 1920 + BitVec.ofNat 64 (wire x sig).length)
    (small : (wire x sig).length ≤ 300) (ptr : s.reg 9 = state) (stack : s.reg 2 + 112 = work)
    (write : (Access.write (state + 184) .double).permitted s.mem = true) :
    let u := execute recordGuard s
    LogicalLocalPath l (linkedAddress l) u (slice l 74 3) (execute publishArgs u) ∧
      (execute publishArgs u).pc = linkedAddress l + BitVec.ofNat 64 (callSite l .publish).offset ∧
      PublishArgs l s (entryState .publish l (linkedAddress l) (execute publishArgs u)) state work (wire x sig) := by
  obtain ⟨_,mem,sp,st,guard⟩ := final_guard c code pc cursor
  rcases guard with ⟨big,_⟩ | ⟨_,ip,len⟩
  · omega
  have loader : CallerCode l (execute recordGuard s) := by
    apply code.retained
    · rw [Reseed.RISCV64.SamePermission,mem];intro; rfl
    · intro q _;rw [mem]
  obtain ⟨path,call,store,top,_,dst,src,count⟩ := publish_call loader ip (by rw [st,ptr,mem];exact write)
  rw [mem,st,ptr,len] at store
  rw [sp] at top src
  rw [st,ptr] at dst
  rw [len] at count
  refine ⟨path,call,jump_publish call store top dst ?_ count⟩
  rw [src,← stack,BitVec.add_assoc];rfl

theorem final_commit {u : CPU} (c : Candidate initial s.mem state work x sk sig)
    (small : (wire x sig).length ≤ 300) (args : PublishArgs l s u state work (wire x sig))
    (view : VirtualState layout m u)
    (loan : CopyLoan layout p (linkedAddress l + relative l .publish) ⟨work,2112⟩ ⟨state,2096⟩ m)
    (plan : Policy layout p) (tick : Nat) :
    ∃ t events cpu, Transfer layout p (linkedAddress l + relative l .publish) m t
        u.mem (wire x sig) events plan tick ∧
      VirtualState layout (applyHistory (during plan tick events.length).reverse t) cpu ∧
      NativeEffects m (applyHistory (during plan tick events.length).reverse t) ∧
      SystemRegistersAgree m t ∧ cpu.pc = linkedAddress l + 0xf8 ∧ cpu.reg 2 = s.reg 2 ∧
      cpu.mem = published s.mem state (wire x sig) ∧ EndResult initial cpu.mem state 0 x sk := by
  obtain ⟨store,back,top,dst,src,countEq,_⟩ := args
  have a := view.regs.gprs 10
  have b := view.regs.gprs 11
  have d := view.regs.gprs 12
  have ret := view.regs.gprs 1
  rw [show readGpr m 10 = (m.regs.get? .x10).map id from rfl,Option.map_id,id_eq,dst] at a
  rw [show readGpr m 11 = (m.regs.get? .x11).map id from rfl,Option.map_id,id_eq,src] at b
  rw [show readGpr m 12 = (m.regs.get? .x12).map id from rfl,Option.map_id,id_eq,countEq] at d
  rw [show readGpr m 1 = (m.regs.get? .x1).map id from rfl,Option.map_id,id_eq,back] at ret
  have len : (output m).size = (wire x sig).length := by
    simp only [output,count,d,Option.getD_some,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega :
      (wire x sig).length < 2^64)]
  obtain ⟨t,events,done,ram⟩ := loan.publish view.ram plan tick c.space small
    (by rw [sourcePointer,b];rfl) (by rw [pointer,a];rfl) len c.ready store
  obtain ⟨mapped,effect,sys,ip,sp,_⟩ := done.resume view ram
  refine ⟨t,events,_,done,mapped,effect,sys,?_,sp.trans top,rfl,?_⟩
  · rw [ip,link,ret];rfl
  · exact c.commit small (fun _ _ => rfl)

end Discv5.RecordBuild.RISCV64
