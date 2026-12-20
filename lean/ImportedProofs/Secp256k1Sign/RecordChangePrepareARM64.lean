import ImportedProofs.Secp256k1Sign.RecordChangeEntryAccessARM64
import ImportedProofs.Secp256k1Sign.RecordChangeEndpointAccessARM64

namespace Discv5.RecordChange.ARM64

open Discv5.EntrySet.ARM64
open Discv5.RecordBuild (StateInput Input stateAt)
open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)
open Arm64

set_option maxHeartbeats 4000000
set_option maxRecDepth 38000
attribute [local irreducible] toEntry toEndpoint

variable {s : State} {base : Address} {e : EntrySet.Entry} {req : Request}
variable {m : Arm64.Memory} {x : Input} {sk : Vector UInt8 32}

theorem prepare_entry (pc : s.pc = base + 64) (tag : kind s = 5#64)
    (read : s.mem.canRead (s.readReg64 .x19 + 8) 8 = true)
    (key : s.mem.canRead (s.readReg64 .x19 + 16) 8 = true)
    (value : s.mem.canRead (s.readReg64 .x19 + 40) 8 = true)
    (fields : EntryFields s.mem.read8 (s.readReg64 .x19) (s.mem.read64 (s.readReg64 .x19+16))
      (s.mem.read64 (s.readReg64 .x19+40)) e)
    (live : s.status = .Running) (valid : e.Valid)
    (data : StateInput m (s.readReg64 .x20) x sk) (order : x.entries.Pairwise SetEndpoint.KeyBefore)
    (stable : Same (window s.mem.read8 (s.readReg64 .x20)) (stateAt m (s.readReg64 .x20)))
    (grant : EntryAccess.Grant s.mem
      ⟨base - BitVec.ofNat 64 (distance .entry),s.sp,(s.readReg64 .x20),base + 116,
        s.readReg64 .x19 + 24,e.key.length,
        s.readReg64 .x19 + 48,e.value.length⟩) :
    Incoming m x sk (toEntry s) ∧ Entry (toEntry s) ∧
      input (toEntry s) = e := by
  obtain ⟨payload,len,val⟩ := entry_event pc tag read key value fields
  obtain ⟨ip,back,root,ptr,_,valuePtr,_, sp,active,mem⟩ := enter_entry s base pc (by rw [tag];decide) read key value
  have incoming : Incoming m x sk (toEntry s) := by
    constructor
    · rw [stateAddress,root];exact data
    · exact order
    · rw [stateAddress,root,mem]
      exact stable
  have layout : EntryAccess.layout (toEntry s) =
      ⟨base - BitVec.ofNat 64 (distance .entry),s.sp,(s.readReg64 .x20),base + 116,
        s.readReg64 .x19 + 24,e.key.length,
        s.readReg64 .x19 + 48,e.value.length⟩ := by
    simp only [EntryAccess.layout,stateAddress,continuation,
      keyLoan,valueLoan,len,val,valuePtr,ip,back,root,ptr,sp]
  rw [← layout] at grant
  rw [← mem] at grant
  refine ⟨incoming,EntryAccess.establish grant incoming (by rw [payload];exact valid) (active.trans live),payload⟩

theorem prepare_endpoint (pc : s.pc = base + 64) (tag : kind s = 4#64)
    (read : s.mem.canRead (s.readReg64 .x19 + 8) 8 = true)
    (fields : EndpointFields s.mem.read8 (s.readReg64 .x19+16)
      (s.mem.read64 (s.readReg64 .x19+16+8#64)) (s.mem.read64 (s.readReg64 .x19+16)) req)
    (live : s.status = .Running)
    (data : StateInput m (s.readReg64 .x20) x sk) (order : x.entries.Pairwise SetEndpoint.KeyBefore)
    (stable : Same (window s.mem.read8 (s.readReg64 .x20)) (stateAt m (s.readReg64 .x20)))
    (grant : EndpointAccess.Grant s.mem
      ⟨base - BitVec.ofNat 64 (distance .endpoint),s.sp,(s.readReg64 .x20),base + 88,
        s.readReg64 .x19 + 16⟩) :
    Incoming m x sk (toEndpoint s) ∧ SetEndpoint.ARM64.Entry (toEndpoint s) ∧
      SetEndpoint.ARM64.requestedEntries (toEndpoint s) = req.writes := by
  obtain ⟨payload,_⟩ := endpoint_event pc tag read fields
  obtain ⟨ip,back,root,ptr,sp,active,mem⟩ := enter_endpoint s base pc tag read
  have incoming : Incoming m x sk (toEndpoint s) := by
    constructor
    · rw [stateAddress,root];exact data
    · exact order
    · rw [stateAddress,root,mem]
      exact stable
  have layout : EndpointAccess.layout (toEndpoint s) =
      ⟨base - BitVec.ofNat 64 (distance .endpoint),s.sp,(s.readReg64 .x20),base + 88,
        s.readReg64 .x19 + 16⟩ := by
    simp only [EndpointAccess.layout,SetEndpoint.ARM64.endpointRegion,stateAddress,SetEndpoint.ARM64.continuation,
      ip,back,root,ptr,sp]
  rw [← layout] at grant
  rw [← mem] at grant
  refine ⟨incoming,EndpointAccess.establish grant incoming (active.trans live),payload⟩

end Discv5.RecordChange.ARM64
