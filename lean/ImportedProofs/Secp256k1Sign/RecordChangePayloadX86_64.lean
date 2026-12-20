import ImportedProofs.Secp256k1Sign.RecordChangeHeader
import ImportedProofs.Secp256k1Sign.RecordChangeEvent
import ImportedProofs.Secp256k1Sign.RecordChangeIncomingX86_64
import ImportedProofs.Secp256k1Sign.RecordChangeRouteX86_64

namespace Discv5.RecordChange.X86_64

open Discv5.RecordBuild.Change
open Discv5.Baseline (Address)
open Discv5.EntrySet.X86_64
open X86
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.X86_64 (byteView byteView_read64)

set_option maxRecDepth 32000
set_option maxHeartbeats 3200000


variable {s : Cpu} {base : Val} {e : EntrySet.Entry} {req : Request}

private theorem frame_push {q : Cpu} {ret : Val} {n : Nat}
    (mem : q.mem = s.mem.writeSize .q (s.regs.rsp - 8) ret)
    (apart : ∀ i < n, 8 ≤ (s.regs.rbx + BitVec.ofNat 64 i - (s.regs.rsp - 8)).toNat) :
    EventFrame s.mem.read q.mem.read s.regs.rbx n := by
  intro i hi
  rw [mem]
  exact store64_outside s.mem _ ret _ (apart i hi)

theorem entry_event (pc : s.rip = base + 51) (live : s.ms = none)
    (tag : kind s = 5#64) (fall : canonical (base + 72) = true)
    (target : canonical (base - BitVec.ofNat 64 (distance .entry)) = true)
    (apart : ∀ i < 48 + e.value.length, 8 ≤ (s.regs.rbx + BitVec.ofNat 64 i - (s.regs.rsp - 8)).toNat)
    (valid : e.Valid) (fields : EntryFields s.mem.read s.regs.rbx
      (s.mem.readSize .q (s.regs.rbx+16)) (s.mem.readSize .q (s.regs.rbx+40)) e) :
    input (toEntry s) = e ∧ keyLength (toEntry s) = e.key.length ∧
      valueLength (toEntry s) = e.value.length := by
  obtain ⟨_,_,_,ptr,n,data,k,_,_,mem⟩ := enter_entry s base pc live (by rw [tag];decide) fall target
  have kept := fields.move valid (frame_push mem apart)
  unfold input keyLoan valueLoan keyLength valueLength
  rw [ptr,n,data,k]
  exact ⟨kept.item,fields.keyLength,fields.valueLength⟩

open Discv5.SetEndpoint.X86_64 (ipBytes requestedEntries family port endpointRegion)

theorem endpoint_event (pc : s.rip = base + 51) (live : s.ms = none)
    (tag : kind s = 4#64) (fall : canonical (base + 72) = true)
    (target : canonical (base - BitVec.ofNat 64 (distance .endpoint)) = true)
    (apart : ∀ i < 48, 8 ≤ (s.regs.rbx + BitVec.ofNat 64 i - (s.regs.rsp - 8)).toNat)
    (fields : EndpointFields s.mem.read (s.regs.rbx+16)
      (s.mem.readSize .q (s.regs.rbx+16+8#64)) (s.mem.readSize .q (s.regs.rbx+16)) req) :
    requestedEntries (toEndpoint s) = req.writes ∧
      (family (toEndpoint s),port (toEndpoint s)) = req.header := by
  obtain ⟨_,_,_,ptr,_,_,mem⟩ := enter_endpoint s base pc live tag fall target
  have same := frame_push mem apart
  have kept := fields.move same
  have word (i : Nat) (fits : i+8 ≤ 48) :
      (toEndpoint s).mem.readSize .q (s.regs.rbx + BitVec.ofNat 64 i) =
      s.mem.readSize .q (s.regs.rbx + BitVec.ofNat 64 i) := by
    rw [byteView_read64,byteView_read64]
    exact EventFrame.word_at (m := byteView s.mem) same i fits (read_count (byteView (toEndpoint s).mem) (s.regs.rbx + BitVec.ofNat 64 i))
  have portEq : port (toEndpoint s) = s.mem.readSize .q (s.regs.rbx + 16) := by
    simp only [port,endpointRegion,ptr]
    exact word 16 (by decide)
  have familyEq : family (toEndpoint s) = s.mem.readSize .q (s.regs.rbx + 16 + 8#64) := by
    simp only [family,endpointRegion,ptr,BitVec.add_assoc]
    exact word 24 (by decide)
  have ip (n : Nat) :
      ipBytes (toEndpoint s) n = ipField (toEndpoint s).mem.read (s.regs.rbx+16) n := by
    simp [ipBytes,ipField,endpointRegion,ptr]
  rw [requestedEntries,portEq,familyEq,ip,ip]
  exact ⟨kept.writes,fields.header⟩

end Discv5.RecordChange.X86_64
