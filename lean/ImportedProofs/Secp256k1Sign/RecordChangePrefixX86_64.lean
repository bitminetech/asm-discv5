import ImportedProofs.Secp256k1Sign.RecordChangePhases
import ImportedProofs.Secp256k1Sign.RecordChangeReportX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeRoundX86_64

namespace Discv5.RecordChange.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerEnter enteredCaller entered_caller_state caller_enter_execution move)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape)
open Discv5.IDSign.X86_64 (parent_events)
open Discv5.RecordBuild.X86_64 (parent_append)

open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change

set_option maxRecDepth 45000
set_option maxHeartbeats 3800000
attribute [local irreducible] RecordBuild.reference

open Crypto.ChaCha20.X86_64 (execute)

def addresses (s : Cpu) : Addresses :=
  ⟨s.rip,s.regs.rsp,s.regs.rdi,s.regs.rsi,rootPtr s,s.mem.readSize .q s.regs.rsp⟩

def prefixState (s t v : Cpu) (ep : Bool) : Block → Cpu
  | .enter => s
  | .call .save => execute prepare s
  | .select => t
  | .entry | .endpoint => execute selectEvent t
  | .call .entry => execute entryArgs (execute selectEvent t)
  | .call .endpoint => execute endpointArgs (execute selectEvent t)
  | .join => v
  | .check => if ep then step ⟨.jmp (.rel 24),2⟩ v else v
  | _ => s

variable {s t u v : Cpu} {x : Input} {req : Request} {sk : Vector UInt8 32}

theorem SameCall.addresses_eq (h : SameCall s u)
    (back : (addresses s).back = (addresses u).back) : addresses s = addresses u := by
  change s.mem.readSize .q s.regs.rsp = u.mem.readSize .q u.regs.rsp at back
  unfold addresses
  rw [back,h.pc,h.stack,h.scratch,h.event,h.root]

theorem prefix_positions {g : Copy.X86_64.Grants}
    (a : SaveGrant g s)
    (h : AfterSave s t x req sk)
    (ret : SetterReturn s.rip req.endpoint t v)
    (fall : canonical (s.rip + 72) = true) (normal : canonical (s.rip + 96) = true)
    (b : Block) (present : b ∈ prefixBlocks req.endpoint) :
    Positioned (addresses s) (prefixState s t v req.endpoint b) b := by
  have first := open_frame s a.live
  have tag : kind t = if req.endpoint then 4#64 else 5#64 := by
    have evt := h.event
    cases evt with
    | entry tag => exact tag
    | endpoint tag fields => cases fields <;> exact tag
  obtain ⟨ip,_,live,regs,_⟩ := dispatch_effect t s.rip h.pc h.regs.1 fall
  have stack := (congrArg Regs.rsp regs).trans h.stack
  have event := (congrArg Regs.rbx regs).trans h.regs.2.2.2.1
  have entry : Positioned (addresses s) s .enter :=
    ⟨by simp [addresses,offset],rfl,a.live,rfl⟩
  have save : Positioned (addresses s) (execute prepare s) (.call .save) :=
    ⟨first.pc,first.stack,first.live,trivial⟩
  have select : Positioned (addresses s) t .select :=
    ⟨h.pc,h.stack,h.regs.1,h.regs.2.2.2.1⟩
  have cont := ret.pc
  cases ep : req.endpoint with
  | false =>
    rw [ep] at tag cont
    rw [tag] at ip
    have args : Positioned (addresses s) (execute selectEvent t) .entry :=
      ⟨ip,stack,live,event⟩
    obtain ⟨next,_,top,active,_⟩ := entry_args (execute selectEvent t) live
    have call : Positioned (addresses s) (execute entryArgs (execute selectEvent t)) (.call .entry) := by
      refine ⟨?_,top.trans stack,active,trivial⟩
      rw [next,ip,BitVec.add_assoc];rfl
    have check : Positioned (addresses s) (v) .check := by
      exact ⟨cont,ret.stack.trans h.stack,ret.live,trivial⟩
    rw [ep] at present
    simp [prefixBlocks] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl
    · exact entry
    · exact save
    · exact select
    · exact args
    · exact call
    · exact check
  | true =>
    rw [ep] at tag cont
    rw [tag] at ip
    have args : Positioned (addresses s) (execute selectEvent t) .endpoint :=
      ⟨ip,stack,live,trivial⟩
    obtain ⟨next,_,top,active,_⟩ := endpoint_args (execute selectEvent t) live
    have call : Positioned (addresses s) (execute endpointArgs (execute selectEvent t)) (.call .endpoint) := by
      refine ⟨?_,top.trans stack,active,trivial⟩
      rw [next,ip,BitVec.add_assoc];rfl
    have join : Positioned (addresses s) v .join :=
      ⟨cont,ret.stack.trans h.stack,ret.live,trivial⟩
    have check : Positioned (addresses s) (step ⟨.jmp (.rel 24),2⟩ v) .check := by
      have dest : v.rip + 26 = s.rip + 96 := by rw [cont,BitVec.add_assoc];rfl
      rw [skip v ret.live (dest.symm ▸ normal),dest]
      exact ⟨rfl,ret.stack.trans h.stack,ret.live,trivial⟩
    rw [ep] at present
    simp [prefixBlocks] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact entry
    · exact save
    · exact select
    · exact args
    · exact call
    · exact join
    · exact check

end Discv5.RecordChange.X86_64
