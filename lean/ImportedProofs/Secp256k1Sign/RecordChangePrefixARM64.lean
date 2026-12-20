import ImportedProofs.Secp256k1Sign.RecordChangePhases
import ImportedProofs.Secp256k1Sign.RecordChangeReportARM64
import ImportedProofs.Secp256k1Sign.RecordChangeRoundARM64

namespace Discv5.RecordChange.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Discv5.Baseline (Address)

open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change

set_option maxRecDepth 45000
set_option maxHeartbeats 3800000
attribute [local irreducible] RecordBuild.reference

def addresses (s : State) : Addresses :=
  ⟨s.pc,s.sp,s.readReg64 .x0,s.readReg64 .x1,rootPtr s,s.readReg64 .lr⟩

def prefixState (s t v : State) (ep : Bool) : Block → State
  | .enter => s
  | .call .save => runDecoded prepare s
  | .select => t
  | .entry | .endpoint => dispatch t
  | .call .entry => runDecoded entryArgs (dispatch t)
  | .call .endpoint => runDecoded endpointArgs (dispatch t)
  | .join => v
  | .check => if ep then runDecoded [.b 28] v else v
  | _ => s

variable {s t u v : State} {x : Input} {req : Request} {sk : Vector UInt8 32}

theorem SameCall.addresses_eq (h : SameCall s u)
    (back : (addresses s).back = (addresses u).back) : addresses s = addresses u := by
  change s.readReg64 .lr = u.readReg64 .lr at back
  unfold addresses
  rw [back,h.pc,h.stack,h.scratch,h.event,h.root]

theorem prefix_positions
    (a : SaveGrant s)
    (h : AfterSave s t x req sk)
    (ret : SetterReturn s.pc req.endpoint t v)
    (read : t.mem.canRead (t.readReg64 .x19 + 8) 8 = true)
    (more : req.endpoint = false → t.mem.canRead (t.readReg64 .x19 + 16) 8 = true ∧
      t.mem.canRead (t.readReg64 .x19 + 40) 8 = true)
    (status : v.readReg64 .x0 = if full x req.writes then 1 else 0)
    (b : Block) (present : b ∈ prefixBlocks req.endpoint) :
    Positioned (addresses s) x req sk (prefixState s t v req.endpoint b) b := by
  have first := open_frame s a.frame a.header
  have tag : kind t = if req.endpoint then 4#64 else 5#64 := by
    have evt := h.event
    cases evt with
    | entry tag => exact tag
    | endpoint tag fields => cases fields <;> exact tag
  obtain ⟨ip,mem,_,sp,regs⟩ := dispatch_effect t s.pc h.pc read
  have arg : (dispatch t).readReg64 .x19 = t.readReg64 .x19 := regs 19 (by decide)
  have stack := sp.trans h.regs.2.1
  have event := arg.trans h.regs.2.2.2.1
  have entry : Positioned (addresses s) x req sk s .enter :=
    ⟨by simp [addresses,offset],rfl,a,rfl⟩
  have save : Positioned (addresses s) x req sk (runDecoded prepare s) (.call .save) :=
    ⟨first.pc,first.stack,trivial,trivial⟩
  have select : Positioned (addresses s) x req sk t .select :=
    ⟨h.pc,h.regs.2.1,read,h.regs.2.2.2.1,tag⟩
  have cont := ret.pc
  cases ep : req.endpoint with
  | false =>
    rw [ep] at tag cont
    rw [tag] at ip
    have access : BlockAccess (dispatch t) .entry := by
      simp only [BlockAccess,mem,arg]
      exact more ep
    have args : Positioned (addresses s) x req sk (dispatch t) .entry :=
      ⟨ip,stack,access,event⟩
    obtain ⟨next,_,top,_⟩ := entry_args (dispatch t) access.1 access.2
    have call : Positioned (addresses s) x req sk (runDecoded entryArgs (dispatch t)) (.call .entry) := by
      refine ⟨?_,top.trans stack,trivial,trivial⟩
      rw [next,ip,BitVec.add_assoc];rfl
    have check : Positioned (addresses s) x req sk (v) .check := by
      exact ⟨cont,ret.stack.trans h.regs.2.1,trivial,status⟩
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
    have args : Positioned (addresses s) x req sk (dispatch t) .endpoint :=
      ⟨ip,stack,trivial,trivial⟩
    obtain ⟨next,_,top,_⟩ := endpoint_args (dispatch t)
    have call : Positioned (addresses s) x req sk (runDecoded endpointArgs (dispatch t)) (.call .endpoint) := by
      refine ⟨?_,top.trans stack,trivial,trivial⟩
      rw [next,ip,BitVec.add_assoc];rfl
    have join : Positioned (addresses s) x req sk v .join :=
      ⟨cont,ret.stack.trans h.regs.2.1,trivial,trivial⟩
    have check : Positioned (addresses s) x req sk (runDecoded [.b 28] v) .check := by
      rw [skip,cont,BitVec.add_assoc]
      exact ⟨rfl,ret.stack.trans h.regs.2.1,trivial,status⟩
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

end Discv5.RecordChange.ARM64
