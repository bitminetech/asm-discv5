import ImportedProofs.Secp256k1Sign.InitSeedSiteRISCV64
import ImportedProofs.Secp256k1Sign.InitSeedAfterRISCV64

namespace Discv5.Init.RISCV64

open Crypto.RISCV64
open Discv5.Baseline (Address)
open Discv5.RecordBuild (stateAt)
open Discv5.RecordBuild.Change (Same)
open EthLibIdentity.Cryptography.Secp256k1 (Fn)
open Discv5.Reseed.RISCV64
open Crypto.RISCV64.SailPort

set_option maxRecDepth 35000
set_option maxHeartbeats 2600000

variable {s t : CPU} {f : Frame} {l : LinkLayout} {c : Config} {d e : Fn} {b : Config}

theorem SeedSite.args (h : SeedSite f s c d) :
    let a := (invoke l f .reseed s)
    a.reg 10 = f.stage ∧ a.reg 11 = f.config + 40 := by
  simp (config := {decide := true}) [invoke,entryState,CPU.put,CPU.reg]
  exact ⟨h.dst,h.src⟩

theorem SeedSite.together (h : SeedSite f s c d) (k : SeedSite f t b e) :
    SameReseedPublic (invoke l f .reseed s) (invoke l f .reseed t) := by
  obtain ⟨dst,src⟩ := h.args (l := l)
  obtain ⟨dst',src'⟩ := k.args (l := l)
  exact ⟨dst.trans dst'.symm,src.trans src'.symm,
    (h.sitePC.invoke_fixed (l := l)).stack.trans (k.sitePC.invoke_fixed (l := l)).stack.symm,
    (h.sitePC.link (l := l)).trans (k.sitePC.link (l := l)).symm⟩

theorem SeedSite.payload (h : SeedSite f s c d) :
    SeedInput (invoke l f .reseed s).mem (key (invoke l f .reseed s)) ((invoke l f .reseed s).reg 11) c := by
  obtain ⟨dst,src⟩ := h.args (l := l)
  rw [key,dst,src,invoke_memory]
  exact h.input

theorem Reseeding.Return.stable {layout ordinary p which base m plan tr final}
    (_view : VirtualState layout m (invoke l f .reseed s))
    (_visible : Visible layout f.stage 2096)
    (off : ∀ i < 2096, i < 112 ∨ 112 + 32 ≤ i →
      SeedApart layout p which base (invoke l f .reseed s) (f.stage + BitVec.ofNat 64 i))
    (r : Reseeding.Return layout ordinary p which base (invoke l f .reseed s) m c plan tr t final) :
    Stable s.mem t.mem f.stage 112 32 := by
  intro i hi away
  have eq := r.outside _ (off i hi away)
  rw [invoke_memory] at eq
  exact eq

end Discv5.Init.RISCV64
