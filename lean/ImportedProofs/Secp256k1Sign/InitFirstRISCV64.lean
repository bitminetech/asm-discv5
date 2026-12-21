import ImportedProofs.Secp256k1Sign.InitPublishPairRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open AES128GHASH.RV64 (octets)
open Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory VirtualState)
open Discv5.RecordChange.RISCV64 (Projected projection)

set_option maxRecDepth 35000
set_option maxHeartbeats 2200000

variable {s t : CPU} {f : Frame} {l : LinkLayout} {c : Config}
    {layout : TranslatedMemory} {m n : RegisterMachine}

structure Staging (f : Frame) (s : CPU) : Prop where
  sitePC : At f s (site .stage)
  dst : s.reg 10 = f.stage
  len : s.reg 11 = 2096

theorem first (s : CPU) :
    Staging (frame s) (openedState s) := by
  obtain ⟨h,dst,len⟩ := opening_at s
  exact ⟨h,dst,len⟩

theorem Staging.pair {p ram base} (h : Staging f s) (k : Staging f t)
    (one : VirtualState layout m (invoke l f .stage s)) (two : VirtualState layout n (invoke l f .stage t))
    (left : Zero.RISCV64.Entry p ram base m)
    (right : Zero.RISCV64.Entry p ram base n) :
    ∃ u v tr, Zeroed 2096 p base m u tr ∧
      Zeroed 2096 p base n v tr := by
  apply zero_pair left right (h.sitePC.public_zero k.sitePC one two (h.dst.trans k.dst.symm)
    (h.len.trans k.len.symm))
  · exact congrArg BitVec.toNat ((incoming_src one).trans h.len)
  · exact congrArg BitVec.toNat ((incoming_src two).trans k.len)

structure KeySite (f : Frame) (s : CPU) : Prop where
  sitePC : At f s (site .publicKey)
  src : s.reg 10 = f.config
  dst : s.reg 11 = f.stage + 32
  zero : ∀ i < 2096, stateAt s.mem f.stage i = 0

theorem Staging.cleared {p : StoreBE.RISCV64.Placement} {ordinary base} {tr} (h : Staging f s)
    (view : VirtualState layout m (invoke l f .stage s))
    (mapping : p.physical = layout.backing) (visible : Visible layout f.stage 2096)
    (entry : Zero.RISCV64.Entry p ordinary base m)
    (done : Zeroed 2096 p base m n tr) :
    Projected layout ordinary m n (invoke l f .stage s) ∧
    KeySite f (evalArgs keyArgs (projection layout n (invoke l f .stage s))) := by
  obtain ⟨proj,pos⟩ := done.after h.sitePC view entry
  obtain ⟨here,mem,src,dst⟩ := At.key_call pos
  refine ⟨proj,⟨here,src,dst,?_⟩⟩
  rw [mem]
  have clear := done.2.2
  rw [StoreBE.RISCV64.pointer,incoming_dst view,h.dst] at clear
  intro i hi
  have zero := clear.zero i hi
  unfold RecordBuild.Change.window StoreBE.RISCV64.virtualMemory at zero
  rw [mapping] at zero
  exact (proj.mapped.ram _ (visible i hi)).symm.trans zero

theorem KeySite.bytes (h : KeySite f s) (data : Slice s.mem f.config 152 c.byte) :
    octets (invoke l f .publicKey s).mem ((invoke l f .publicKey s).reg 10) 32 = c.key.toList := by
  simp (config := {decide := true}) [invoke,entryState,CPU.put,CPU.reg]
  change octets s.mem (s.reg 10) 32 = _
  rw [h.src]
  exact data.config_key.octets

theorem KeySite.together (h : KeySite f s) (k : KeySite f t) :
    Discv5.Imported.Secp256k1PublicKey.RISCV64.PublicEntry (invoke l f .publicKey s) (invoke l f .publicKey t) := by
  refine ⟨(h.sitePC.invoke_fixed (l := l)).stack.trans (k.sitePC.invoke_fixed (l := l)).stack.symm,
    ?_,?_,(h.sitePC.link (l := l)).trans (k.sitePC.link (l := l)).symm⟩
  all_goals simp (config := {decide := true}) [invoke,entryState,CPU.put,CPU.reg]
  · exact h.src.trans k.src.symm
  · exact h.dst.trans k.dst.symm

end Discv5.Init.RISCV64
