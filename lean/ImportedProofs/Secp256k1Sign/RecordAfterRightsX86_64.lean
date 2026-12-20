import ImportedProofs.Secp256k1Sign.RecordTailEntryX86_64
import ImportedProofs.Secp256k1Sign.RecordReturnPathX86_64

namespace Discv5.RecordBuild.X86_64
open X86
open Crypto.Baseline (Authority BorrowScope)
open Discv5.Baseline (Address Region)
open Crypto.X86_64 (byteView read64_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000

variable {state work base addr : Val} {l : LinkLayout} {edge : Edge} {a : Authority}
    {i s t u v : Cpu} {m n : Mem} {x : Input} {sk : Vector UInt8 32} {kind : Envelope}
    {bs : List UInt8} {size : Nat} {dst : Region}

open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment Event)
open Discv5.IDSign.X86_64 (Nested Preserved Scheduled)
open Discv5.IDVerify.X86_64.CallerABI (returnPC)
variable {scope : BorrowScope}

theorem ResidentCall.retained {c : Nested false .linux addr}
    (asset : ResidentCall a l base work edge bs size dst c.cpu.mem)
    (pos : SignPosition state work c.cpu) (room : SignSpace state work 1992)
    (rights : ScopedAuthority scope a) (kept : Preserved c scope t) :
    ResidentCall a l base work edge bs size dst t.mem := by
  apply asset.transport
  intro q hit
  have cell : (byteView t.mem).cells q = (byteView c.cpu.mem).cells q := by
    apply kept q (rights.exec q (asset.fetch q hit))
    rintro (scratch | result)
    · rw [pos.private_window] at scratch
      exact asset.apart q hit (.inl (regionSlice_inside _ 0 1984 room.valid
        (by change 0+1984 ≤ 1992;decide) q scratch))
    · rw [pos.output_eq] at result
      obtain ⟨j,hj,eq⟩ := contains_offset (room.result_inside q result)
      exact asset.apart q hit (.inr ⟨j,by omega,eq⟩)
  simpa only [Crypto.X86_64.byteView_read] using Crypto.ARM64.Imported.read8_of_cell _ cell

theorem AfterAssets.retained {c : Nested false .linux addr}
    (assets : AfterAssets a l base state work m)
    (before : RecordBuild.Stable work 1992 56 (byteView m) (byteView c.cpu.mem))
    (pos : SignPosition state work c.cpu) (room : SignSpace state work 1992)
    (rights : ScopedAuthority scope a) (kept : Preserved c scope t) :
    AfterAssets a l base state work t.mem := by
  have call := assets.updated before
  exact ⟨call.header.retained pos room rights kept,call.octets.retained pos room rights kept,
    call.body.retained pos room rights kept,
    ⟨call.publication.helper.retained pos room rights kept,call.publication.writable,call.publication.target⟩,
    assets.buffer,assets.slot⟩

theorem AtSigner.returned {env : Environment scope} {tick : Nat} {events : List Event}
    {c : Nested false .linux (childPC l i.rip .sign)}
    (h : AtSigner l i.rip (statePtr i) i x sk (byteView i.mem) s c scope)
    (run : Scheduled c env tick events t) (rights : ScopedAuthority scope a)
    (before : RecordBuild.Stable (workPtr i) 1992 56 (byteView i.mem) (byteView c.cpu.mem))
    (df : c.cpu.flags.df = false)
    (assets : AfterAssets a l i.rip (statePtr i) (workPtr i) i.mem)
    (off : ∀ q, savedAt i q → ¬Copy.ARM64.Within (statePtr i + 184) 308 q)
    (live : i.ms = none) (ret : canonical (returnPC i) = true) :
    ∃ out trace, RecordTail (headerAuth a) (bytesAuth a) (copyAuth a) l i.rip (statePtr i) (workPtr i)
        x sk (byteView i.mem) (afterSign t) out trace ∧
      RecordWrite (statePtr i) (workPtr i) true (byteView (afterSign t).mem) (byteView out.mem) ∧
      ReturnPath i x sk out := by
  have pos : SignPosition (statePtr i) (workPtr i) c.cpu :=
    ⟨h.issued.key,h.issued.hash,h.issued.dst,h.issued.stack⟩
  have done := h.retired run
  have kept := assets.retained before pos h.room rights run.2.2.1
  obtain ⟨_,_,mem,_,direction⟩ := status_branch done.resume.back done.live done.small h.mid h.exit
  have forward : t.flags.df = false := (congrArg (fun z => z.2.2.2.2) run.2.1.platform).trans df
  obtain ⟨out,trace,tailRun,point,saved,write⟩ :=
    done.resume.tail h.room off (direction.trans forward) (show AfterAssets a l i.rip
      (statePtr i) (workPtr i) (afterSign t).mem by rw [afterSign,mem];exact kept)
  exact ⟨out,trace,tailRun,write,point.return_path saved live ret⟩

end Discv5.RecordBuild.X86_64
