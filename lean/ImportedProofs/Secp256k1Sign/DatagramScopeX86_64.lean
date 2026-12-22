import ImportedProofs.Secp256k1Sign.DatagramTwinX86_64
import ImportedProofs.Secp256k1Sign.InitScopeX86_64

namespace Discv5.OnDatagram.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move move_effect)
open Crypto.P256.PointLoad.X86_64 (parentTrace Image)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordChange.X86_64 (stack_view leave_view Protected protect)
open Discv5.RecordBuild.X86_64 (parent_append Covered covered_add covered_self reported EventsSafe)
open Discv5.IDVerify.X86_64.CallerABI (returnPC Returned)
open Discv5.RequestFind.X86_64 (Authority)
open Discv5.Baseline (Address)
open Discv5.RecordBuild.Change (covers)
open Crypto.Baseline (BorrowScope)

set_option maxRecDepth 52000
set_option maxHeartbeats 5400000

variable {s t : Cpu} {b : Buffers} {l : LinkLayout} {scope : BorrowScope}

open Crypto.HMACSHA256.X86_64 (saveSlots returnSlots popInstruction)
open Crypto.Kzg.FrMul.X86_64 (pushInstruction)
open Discv5.RecordChange.X86_64 (pushTrace)
open Discv5.RecordBuild.X86_64 (popTrace)

structure FrameRights (scope : BorrowScope) (s : Cpu) (b : Buffers) : Prop where
  text : covers scope.protected s.rip extent
  stack : covers scope.exclusive (s.regs.rsp - 56) 56
  pushed : covers scope.exclusive (s.regs.rsp - 56 - 8) 8
  link : covers scope.protected s.regs.rsp 8
  work : covers scope.exclusive b.scratch 65536
  event : covers scope.protected b.event 56

def inRange (s : Cpu) (b : Buffers) (d : DataAccess) :=
  Covered (s.regs.rsp - 56) 56 d.address d.bytes ∨
  Covered (s.regs.rsp - 56 - 8) 8 d.address d.bytes ∨
  (d.write = false ∧ Covered s.regs.rsp 8 d.address d.bytes) ∨
  Covered b.scratch 65536 d.address d.bytes ∨
  d.write = false ∧ Covered b.event 56 d.address d.bytes

def contained (s : Cpu) (b : Buffers) (tr : List Event) :=
  ∀ e ∈ tr, Covered s.rip extent e.1 e.2.1.len ∧ ∀ d ∈ e.2.2, inRange s b d

theorem FrameRights.byte {d : DataAccess} (h : FrameRights scope s b) (ok : inRange s b d)
    (k : Nat) (small : k < d.bytes) :
    scope.protected (d.address + BitVec.ofNat 64 k) ∧
    (d.write = true → scope.exclusive (d.address + BitVec.ofNat 64 k)) := by
  rcases ok with a | a | ⟨read,a⟩ | a | ⟨read,a⟩
  all_goals obtain ⟨j,fit,eq⟩ := a.byte k small
  all_goals rw [eq]
  · exact ⟨.inr (h.stack j fit),fun _ => h.stack j fit⟩
  · exact ⟨.inr (h.pushed j fit),fun _ => h.pushed j fit⟩
  · exact ⟨h.link j fit,fun write => by simp [read] at write⟩
  · exact ⟨.inr (h.work j fit),fun _ => h.work j fit⟩
  · exact ⟨h.event j fit,fun write => by simp [read] at write⟩

theorem FrameRights.protected {tr} (h : FrameRights scope s b) (ok : contained s b tr) :
    Protected scope (tr.map reported) := by
  apply protect
  apply EventsSafe.allowed
  intro e hit
  obtain ⟨pc,data⟩ := ok e hit
  refine ⟨?_,?_,fun _ no => no,fun _ no => no⟩
  · rintro _ (⟨k,fit,rfl⟩ | ⟨d,mem,_,k,fit,rfl⟩)
    · obtain ⟨b,small,eq⟩ := pc.byte k fit
      exact eq.symm ▸ h.text b small
    · exact (h.byte (data d mem) k fit).1
  · rintro _ ⟨d,mem,write,k,fit,rfl⟩
    exact (h.byte (data d mem) k fit).2 write

def Addresses (s : Cpu) (b : Buffers) (t : Cpu) : Block → Prop
  | .entry => t.regs.rsp = s.regs.rsp
  | .exit | .call _ => t.regs.rsp = s.regs.rsp-56
  | .family | .clear | .decode | .message => t.regs.r15 = b.scratch
  | .packet => t.regs.r15 = b.scratch ∧ t.regs.rbx = b.event
  | _ => True

theorem AtSite.inside {part : Block} {sp : Word} (h : AtSite s.rip sp part t)
    (l : LinkLayout) (addr : Addresses s b t part) :
    contained s b (parentTrace (block l part) t) := by
  have pc := h.pc
  have live := h.live
  cases part <;> simp only [offset,Addresses] at pc addr
  case entry =>
    have shape : (callerEnter 8 4).all (fun i => (wrapperShape i.op).isSome) = true := by decide +kernel
    have off : s.regs.rsp - 8#64 = s.regs.rsp - 56 + 48#64 := by bv_omega
    have frame := entered_caller_state t 8 4
    rw [open_decoded,prepare,parent_append,parent_events shape,stack_view _ live,
      caller_enter_execution _ _ _ live,argument_events _ (frame.1.trans live),frame.2.1,pc,addr]
    simp only [pushTrace,saveSlots,off,contained,inRange]
    generalize s.regs.rsp - 56 = p
    simp (config := {decide := true}) [extent,covered_add,covered_self,move,pushInstruction,
      BitVec.sub_eq_add_neg,BitVec.add_assoc]
  case exit =>
    rw [exit_decoded,leave_view _ live,pc,addr]
    simp only [popTrace,returnSlots,contained,inRange]
    generalize he : s.regs.rsp - 56 = p
    have ret : p + 56#64 = s.regs.rsp := by bv_omega
    simp (config := {decide := true}) [extent,ret,covered_add,covered_self,popInstruction,BitVec.add_assoc]
  case call e =>
    rw [call_events,pc,addr]
    cases e <;> simp (config := {decide := true}) [-Prod.forall,contained,extent,inRange,
      branch,covered_add,covered_self,site]
  case' family => rw [family_decoded,family_events t live,pc,addr]
  case' clear => rw [clear_decoded,clear_events t live,pc,addr]
  case' packet => rw [packet_decoded,packet_events t live,pc,addr.1,addr.2]
  case' decode => rw [decode_decoded,decode_events t live,pc,addr]
  case' status =>
    have view : parentTrace (block l .status) t =
        [(t.rip,checkStatus,[]),(t.rip+3,⟨.jcc .ne 71,2⟩,[])] := by
      rw [block,parentTrace,step_test_reg_reg .q .rax .rax live]
      rfl
    rw [view,pc]
  case' message =>
    have a := reset_effect t live
    rw [message_decoded,parent_append,flag_events _ _ a.2.1,a.1,reset_events t live,pc,addr]
  case' challenge => rw [challenge_decoded,flag_events t _ live,pc]
  case' afterMessage =>
    change contained s b [(t.rip,⟨.jmp (.rel 18),2⟩,[])]
    rw [pc]
  case' afterChallenge =>
    change contained s b [(t.rip,⟨.jmp (.rel 5),2⟩,[])]
    rw [pc]
  all_goals simp (config := {decide := true}) [-Prod.forall,contained,inRange,extent,covered_add,
    packetArgs,decodeArgs,resetArgs,move,compareEvent,checkStatus,BitVec.add_assoc]

end Discv5.OnDatagram.X86_64
