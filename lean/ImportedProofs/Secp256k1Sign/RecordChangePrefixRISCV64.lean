import ImportedProofs.Secp256k1Sign.RecordChangePhases
import ImportedProofs.Secp256k1Sign.RecordChangeReportRISCV64
import ImportedProofs.Secp256k1Sign.RecordChangeRoundRISCV64

namespace Discv5.RecordChange.RISCV64

open LeanRV64D Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.RecordBuild.RISCV64 (wrapperObservations)
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState PeerPlatform PeerWrite PeerLocalPath
  NativeEffects SamePermission applyPeer)
open Discv5.RISCV64.LinuxRAM (RAMFrame)

open Discv5.RecordBuild (Input)
open Discv5.RecordBuild.Change

set_option maxRecDepth 45000
set_option maxHeartbeats 3800000
attribute [local irreducible] RecordBuild.reference

def addresses (s : CPU) : Addresses :=
  ⟨s.pc,s.reg 2,s.reg 10,s.reg 11,rootPtr s,s.reg 1⟩

def prefixState (s t v : CPU) (ep : Bool) : Block → CPU
  | .enter => s
  | .call .save => openedState s
  | .select => t
  | .entry | .endpoint => applyArgs selectEvent t
  | .call .entry => applyArgs entryArgs (applyArgs selectEvent t)
  | .call .endpoint => applyArgs endpointArgs (applyArgs selectEvent t)
  | .join => v
  | .check => if ep then (⟨.jump 20,2⟩ : Instruction).step v else v
  | _ => s

variable {s t u v : CPU} {x : Input} {req : Request} {sk : Vector UInt8 32}

theorem SameCall.addresses_eq (h : SameCall s u)
    (back : (addresses s).back = (addresses u).back) : addresses s = addresses u := by
  change s.reg 1 = u.reg 1 at back
  unfold addresses
  rw [back,h.pc,h.stack,h.scratch,h.event,h.root]

theorem prefix_positions
    (h : AfterSave s t x req sk)
    (ret : SetterReturn s.pc req.endpoint t v)
    (b : Block) (present : b ∈ prefixBlocks req.endpoint) :
    Positioned (addresses s) (prefixState s t v req.endpoint b) b := by
  have first := open_frame s
  have tag : kind t = if req.endpoint then 4#64 else 5#64 := by
    have evt := h.event
    cases evt with
    | entry tag => exact tag
    | endpoint tag fields => cases fields <;> exact tag
  obtain ⟨ip,_,_,arg,_⟩ := dispatch_effect t s.pc h.pc
  have event := arg.trans h.regs.2.2.1
  have entry : Positioned (addresses s) s .enter :=
    ⟨by simp [addresses,offset],rfl,rfl⟩
  have save : Positioned (addresses s) (openedState s) (.call .save) :=
    ⟨first.pc,trivial⟩
  have select : Positioned (addresses s) t .select :=
    ⟨h.pc,h.regs.2.2.1⟩
  have cont := ret.pc
  cases ep : req.endpoint with
  | false =>
    rw [ep] at tag cont
    rw [tag] at ip
    have args : Positioned (addresses s) (applyArgs selectEvent t) .entry :=
      ⟨ip,event⟩
    obtain ⟨next,_,_,_⟩ := entry_args (applyArgs selectEvent t)
    have call : Positioned (addresses s) (applyArgs entryArgs (applyArgs selectEvent t)) (.call .entry) := by
      refine ⟨?_,trivial⟩
      rw [next,ip,BitVec.add_assoc];rfl
    have check : Positioned (addresses s) (v) .check := by
      exact ⟨cont,trivial⟩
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
    have args : Positioned (addresses s) (applyArgs selectEvent t) .endpoint :=
      ⟨ip,trivial⟩
    obtain ⟨next,_,_,_⟩ := endpoint_args (applyArgs selectEvent t)
    have call : Positioned (addresses s) (applyArgs endpointArgs (applyArgs selectEvent t)) (.call .endpoint) := by
      refine ⟨?_,trivial⟩
      rw [next,ip,BitVec.add_assoc];rfl
    have join : Positioned (addresses s) v .join :=
      ⟨cont,trivial⟩
    have check : Positioned (addresses s) ((⟨.jump 20,2⟩ : Instruction).step v) .check := by
      rw [skip,cont,BitVec.add_assoc]
      exact ⟨rfl,trivial⟩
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

end Discv5.RecordChange.RISCV64
