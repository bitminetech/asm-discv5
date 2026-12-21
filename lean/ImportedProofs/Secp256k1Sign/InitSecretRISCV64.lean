import ImportedProofs.Secp256k1Sign.InitKeyFrameRISCV64
import ImportedProofs.Secp256k1Sign.InitPrivate

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same window)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.RecordChange.RISCV64 (Projected projection)

set_option maxRecDepth 35000
set_option maxHeartbeats 2800000

variable {s t : CPU} {f : Frame} {l : LinkLayout} {c : Config} {d e : Fn}
    {layout : TranslatedMemory} {m n : RegisterMachine}

theorem SecretSite.pair {p base} (h : SecretSite f s d) (k : SecretSite f t e)
    (one : VirtualState layout m (invoke l f .secret s)) (two : VirtualState layout n (invoke l f .secret t))
    (left : Copy.RISCV64.Entry p base m)
    (right : Copy.RISCV64.Entry p base n) :
    ∃ u v tr, Copied 32 p base m u tr ∧
      Copied 32 p base n v tr := by
  apply copy_pair left right (h.sitePC.public_copy k.sitePC one two (h.dst.trans k.dst.symm)
    (h.src.trans k.src.symm) (h.len.trans k.len.symm))
  · exact congrArg BitVec.toNat ((incoming_len one).trans h.len)
  · exact congrArg BitVec.toNat ((incoming_len two).trans k.len)

structure ExpandSite (f : Frame) (s : CPU) (c : Config) (d : Fn) : Prop where
  sitePC : At f s (site .decompress)
  src : s.reg 10 = f.stage + 32
  dst : s.reg 11 = f.sp + 112
  encoded : Encoded s.mem (f.stage + 32) d
  bytes : Same (stateAt s.mem f.stage) (keys c d)

private theorem local_view {p : Copy.RISCV64.Placement} {q : Address} {len : Nat}
    (mapping : p.physical = layout.backing) (visible : Visible layout q len)
    (ram : layout.Agrees m s.mem) : ∀ i < len,
      window (Copy.RISCV64.virtualMemory p m) q i = stateAt s.mem q i := by
  intro i hi
  unfold window Copy.RISCV64.virtualMemory
  rw [mapping]
  exact ram _ (visible i hi)

theorem SecretSite.copy {p : Copy.RISCV64.Placement} {base} {tr} (h : SecretSite f s d)
    (conf : Slice s.mem f.config 152 c.byte)
    (view : VirtualState layout m (invoke l f .secret s)) (mapping : p.physical = layout.backing)
    (cfg : Visible layout f.config 32) (off : Visible layout f.stage 2096)
    (sep : SeparateKey p.physical f.stage)
    (entry : Copy.RISCV64.Entry p base m)
    (done : Copied 32 p base m n tr) :
    Projected layout p.ordinary m n (invoke l f .secret s) ∧
    ExpandSite f (evalArgs decompressArgs (projection layout n (invoke l f .secret s))) c d := by
  obtain ⟨proj,pos,last⟩ := done.after h.sitePC view entry
  rw [h.dst,h.len] at last
  obtain ⟨call,mem,src,dst⟩ := At.decompress_call pos last
  have moved := done.2.2
  rw [Copy.RISCV64.pointer,Copy.RISCV64.sourcePointer,incoming_dst view,incoming_src view,h.dst,h.src] at moved
  obtain ⟨data,enc⟩ := moved.pack (n := (projection layout n (invoke l f .secret s)).mem) h.encoded h.blank conf
    (local_view (s := s) mapping cfg (incoming_memory view))
    (local_view (s := s) mapping off (incoming_memory view))
    (local_view (s := (projection layout n (invoke l f .secret s))) mapping off proj.mapped.ram) sep
  refine ⟨proj,⟨call,src,dst,?_,?_⟩⟩
  · rw [mem]; exact enc
  · rw [mem]; exact data

end Discv5.Init.RISCV64
