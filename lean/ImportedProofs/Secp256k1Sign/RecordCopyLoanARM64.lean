import Proofs.ARM64.ImportedCallerEntry
import ImportedProofs.Secp256k1Sign.RecordBodyArgsARM64

namespace Discv5.RecordBuild.ARM64
open Discv5.Baseline (Address Region)
open Discv5.Copy.ARM64
open Arm64
open Crypto.ARM64.Imported (caller_read_of_bytes caller_write_of_bytes)

structure CopyLoan (src dst : Region) (s : State) : Prop where
  running : Live s.pc (continuation s) s
  text : Region.Valid ⟨s.pc,48⟩
  separate : (⟨s.pc,48⟩ : Region).Disjoint dst
  aligned : s.sp.toNat % 16 = 0
  link : (continuation s).toNat % 4 = 0
  executable : s.mem.canExec (continuation s) 4 = true
  reads : ∀ a, src.Contains a → s.mem.canRead a 1 = true
  writes : ∀ a, dst.Contains a → s.mem.canWrite a 1 = true

variable {s : State} {src dst : Region}

theorem CopyLoan.entry (loan : CopyLoan src dst s)
    (read : Slice src ⟨source s,size s⟩) (write : Slice dst ⟨destination s,size s⟩)
    (away : (⟨source s,size s⟩ : Region).Disjoint ⟨destination s,size s⟩) : Entry s := by
  refine ⟨⟨loan.running,rfl,?_,?_,?_,?_⟩,loan.text,read.valid,write.valid,loan.aligned,loan.link,loan.executable⟩
  · apply caller_write_of_bytes
    exact fun i fit => loan.writes _ (write.contained _ (offset_in write.valid fit))
  · apply caller_read_of_bytes
    exact fun i fit => loan.reads _ (read.contained _ (offset_in read.valid fit))
  · rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
    apply loan.separate _ (offset_in loan.text hi)
    rw [eq]
    exact write.contained _ (offset_in write.valid hj)
  · rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,eq⟩
    apply away _ (offset_in read.valid hi)
    rw [source,eq]
    exact offset_in write.valid hj

end Discv5.RecordBuild.ARM64
