import ImportedProofs.Secp256k1Sign.RecordLoopUpdateX86_64
import ImportedProofs.Secp256k1Sign.RecordSealedX86_64
import ImportedProofs.Secp256k1Sign.RecordListRunX86_64

namespace Discv5.RecordBuild.X86_64
open Discv5.Baseline (Address)
set_option maxRecDepth 38000
set_option maxHeartbeats 2500000

variable {state work base : Address} {l : LinkLayout} {x : Input}
    {kind : Envelope} {sig sig' : Bytes}

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Copy.X86_64 (Grants continuation Observation)

variable {s t s' t' : Cpu} {events events' : List Observation} {g g' : Grants}

variable {xs : List RLPHeader.X86_64.Access} {a : RLPHeader.X86_64.Authority}

theorem ListRun.local_write (h : ListRun a l base state work kind x s t xs)
    (fit : (payload x).length ≤ 233) : LocalWrite work true (byteView s.mem) (byteView t.mem) := by
  have bound := (kind.bounds fit).2.2.2
  rw [h.written.effect,Envelope.dest]
  have prep := list_args kind s h.live
  refine Update.trans (n := byteView (listCall l base kind s).mem) ?_ (RecordBuild.local_write _ _ _ _ _ (by omega))
  change LocalWrite _ _ _ (byteView ((execute (listArgs kind) s).mem.writeSize .q
    ((execute (listArgs kind) s).regs.rsp - 8#64) _))
  rw [prep.memory,prep.stack,h.top]
  exact return_write _ _ _

theorem AppendRun.local_write (h : AppendRun g l base state work kind x sig s t events)
    (fit : (payload x).length ≤ 233) : LocalWrite work true (byteView s.mem) (byteView t.mem) := by
  have bound := (kind.body_bounds fit).2
  have prep := body_args s h.live
  have ptr : (bodyCall l base kind s).regs.rdi = kind.cursor work (payload x).length := prep.pointer.trans h.cursor
  rw [h.transfer.writes,ptr,Envelope.cursor]
  refine Update.trans (n := byteView (bodyCall l base kind s).mem) ?_ (RecordBuild.local_write _ _ _ _ _ (by omega))
  change LocalWrite _ _ _ (byteView ((execute bodyArgs s).mem.writeSize .q
    ((execute bodyArgs s).regs.rsp - 8#64) _))
  rw [prep.memory,prep.stack,h.top]
  exact return_write _ _ _

theorem Seal.local_write {bs : ByteArray} {trace : List RLPBytes.X86_64.Access} {b : RLPBytes.X86_64.Authority}
    (h : Seal b state work x bs s t trace) :
    LocalWrite work true (byteView s.mem) (byteView t.mem) := by
  have bound := (Envelope.record.bounds h.pos.ready.fits).2.2.1
  have size := h.pos.ready.size
  have ptr : (RLPBytes.X86_64.output s).base = sigStart work x := h.pos.cursor
  rw [h.done.memory,ptr,write_projection,sig_start,sigOff]
  exact RecordBuild.local_write _ _ _ _ _ (by omega)

end Discv5.RecordBuild.X86_64
