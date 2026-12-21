import ImportedProofs.Secp256k1Sign.InitSequenceX86_64

namespace Discv5.Init.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.EntrySet.X86_64

set_option maxRecDepth 40000
set_option maxHeartbeats 2900000

variable {s t : Cpu} {f : Frame} {l : LinkLayout} {c : Config} {d : Fn} {e : Edge}

theorem Space.fits (space : Space f) : f.stage.toNat + 2096 ≤ 2^64 := by
  have bound := space.high
  rw [Frame.stage,BitVec.toNat_add,show (64 : Address).toNat = 64 from rfl,Nat.mod_eq_of_lt (by omega)]
  exact bound

theorem At.entry_apart (h : At f s (site e)) (space : Space f) (i : Nat) (hi : i < 2096) :
    ¬ (stack (invoke l f e s)).Contains (f.stage + BitVec.ofNat 64 i) := by
  have sp : (invoke l f e s).regs.rsp = f.sp - 8#64 := congrArg (· - 8#64) h.stack
  rw [stack,sp,BitVec.sub_sub]
  exact space.outside (k := 88) (size := 80) (by decide) (by decide) hi

theorem At.endpoint_apart (h : At f s (site e)) (space : Space f) (i : Nat) (hi : i < 2096) :
    ¬ (SetEndpoint.X86_64.stack (invoke l f e s)).Contains (f.stage + BitVec.ofNat 64 i) := by
  have sp : (invoke l f e s).regs.rsp = f.sp - 8#64 := congrArg (· - 8#64) h.stack
  rw [SetEndpoint.X86_64.stack,sp,BitVec.sub_sub]
  exact space.outside (k := 168) (size := 160) (by decide) (by decide) hi

theorem At.table_kept (h : At f s (site e)) (space : Space f) :
    Same (window (invoke l f e s).mem.read f.stage) (stateAt (byteView s.mem) f.stage) :=
  fun i hi => h.push_keeps (l := l) space.stage i hi

theorem At.pool_kept (h : At f s (site e)) (off : OffLink f f.pool labels.length)
    (pool : Pool s.mem.read f.pool) : Pool (invoke l f e s).mem.read f.pool :=
  fun i hi => (h.push_keeps (l := l) off i hi).trans (pool i hi)

theorem At.config_kept (h : At f s (site e)) (off : OffLink f f.config 152)
    (config : Slice (byteView s.mem) f.config 152 c.byte) : Slice (byteView (invoke l f e s).mem) f.config 152 c.byte := by
  intro i hi
  rw [Crypto.X86_64.byteView_read]
  exact (h.push_keeps (l := l) off i hi).trans (config i hi)

end Discv5.Init.X86_64
