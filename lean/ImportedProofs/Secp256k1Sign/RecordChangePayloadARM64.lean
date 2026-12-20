import ImportedProofs.Secp256k1Sign.RecordChangeHeader
import ImportedProofs.Secp256k1Sign.RecordChangeEvent
import ImportedProofs.Secp256k1Sign.RecordChangeIncomingARM64
import ImportedProofs.Secp256k1Sign.RecordChangeRouteARM64

namespace Discv5.RecordChange.ARM64

open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)
open Discv5.EntrySet.ARM64
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

private theorem field_read (m : Memory) (a : Address) (n : Nat) :
    readBytes m a n = field m.read8 a n := by
  unfold readBytes
  have h := RecordBuild.ARM64.octets_read m a n
  unfold RLPBytes.ARM64.readBytes at h
  rw [h,List.map_map]
  change _ = AES128GHASH.RV64.octets m a n
  simp [Function.comp_def]


variable {s : State} {base : Address} {e : EntrySet.Entry} {req : Request}

theorem entry_event (pc : s.pc = base + 64) (tag : kind s = 5#64)
    (read : s.mem.canRead (s.readReg64 .x19 + 8) 8 = true)
    (key : s.mem.canRead (s.readReg64 .x19 + 16) 8 = true)
    (value : s.mem.canRead (s.readReg64 .x19 + 40) 8 = true)
    (fields : EntryFields s.mem.read8 (s.readReg64 .x19) (s.mem.read64 (s.readReg64 .x19+16))
      (s.mem.read64 (s.readReg64 .x19+40)) e) :
    input (toEntry s) = e ∧ keyLength (toEntry s) = e.key.length ∧
      valueLength (toEntry s) = e.value.length := by
  obtain ⟨_,_,_,ptr,n,data,k,_,_,mem⟩ := enter_entry s base pc (by rw [tag];decide) read key value
  unfold input keyLoan valueLoan keyLength valueLength
  rw [ptr,n,data,k,mem,field_read,field_read]
  exact ⟨fields.item,fields.keyLength,fields.valueLength⟩

open Discv5.SetEndpoint.ARM64 (ipBytes requestedEntries family port endpointRegion)

theorem endpoint_event (pc : s.pc = base + 64) (tag : kind s = 4#64)
    (read : s.mem.canRead (s.readReg64 .x19 + 8) 8 = true)
    (fields : EndpointFields s.mem.read8 (s.readReg64 .x19+16)
      (s.mem.read64 (s.readReg64 .x19+16+8#64)) (s.mem.read64 (s.readReg64 .x19+16)) req) :
    requestedEntries (toEndpoint s) = req.writes ∧
      (family (toEndpoint s),port (toEndpoint s)) = req.header := by
  obtain ⟨_,_,_,ptr,_,_,mem⟩ := enter_endpoint s base pc tag read
  have ip (n : Nat) : ipBytes (toEndpoint s) n = ipField s.mem.read8 (s.readReg64 .x19+16) n := by
    apply Vector.ext
    intro i hi
    simp [ipBytes,ipField,endpointRegion,ptr,mem]
  simp only [requestedEntries,ip,family,port,endpointRegion,mem,ptr]
  exact ⟨fields.writes,fields.header⟩

end Discv5.RecordChange.ARM64
