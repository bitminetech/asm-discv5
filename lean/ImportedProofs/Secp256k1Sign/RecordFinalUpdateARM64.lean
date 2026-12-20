import ImportedProofs.Secp256k1Sign.RecordFinishARM64
import ImportedProofs.Secp256k1Sign.RecordWritten
import ImportedProofs.Secp256k1Sign.RecordBuiltUpdateARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address)
set_option maxRecDepth 46000
set_option maxHeartbeats 4000000
attribute [local irreducible] signature wire

variable {state work base : Address} {l : LinkLayout} {x : Input} {sk : Vector UInt8 32}
  {m : Arm64.Memory} {sig : ByteArray}

open Arm64 Crypto.ARM64.Imported
open Discv5.Copy.ARM64 (Observation)
variable {s t u : State} {xs : List RLPHeader.ARM64.Access}
    {ys : List RLPBytes.ARM64.Access} {events : List Observation}

variable {v : State}

theorem Produced.final_update {out trace} (h : Produced l base state work x sk m sig s t u v xs ys events)
    (write : v.mem.canWrite (state + 184) 8 = true)
    (publishedRun : Publication l x sig v out trace) : RecordWrite state work false s.mem out.mem := by
  refine (h.local_write.record state).trans ?_
  obtain ⟨mem,_,_,st,guard⟩ := final_guard h.candidate h.pc h.stack h.cursor
  cases publishedRun with
  | reject => rw [mem];exact Update.refl _ _
  | @release t events small copy =>
    rcases guard with ⟨big,_⟩ | ⟨_,ip,len⟩
    · omega
    have permission : (runDecoded recordGuard v).mem.canWrite
        ((runDecoded recordGuard v).readReg64 .x19 + 184#64) 8 = true := by rw [mem,st,h.ptr];exact write
    obtain ⟨_,_,_,store,_,_,dst,_⟩ := publish_call l ip permission
    rw [st,h.ptr] at dst
    rw [mem,st,h.ptr,len] at store
    change RecordWrite _ _ _ _ t.mem
    rw [copy.writes,Copy.ARM64.destination,publishEntry,dst,store]
    exact record_write _ _ _ _ small

end Discv5.RecordBuild.ARM64
