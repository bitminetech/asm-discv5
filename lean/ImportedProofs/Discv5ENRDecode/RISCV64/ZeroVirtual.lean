import ImportedProofs.Discv5ENRDecode.RISCV64.ZeroState

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Discv5.StoreBE.RISCV64 (Placement pointer link virtualMemory)
open Discv5.Zero.RISCV64 (Entry Completed count output publicTrace Kept Backing)
open Discv5.SendWhoareyou.RISCV64 (zero_region_byte)

variable {layout : TranslatedMemory} {m out : RegisterMachine} {s : CPU} {base : Addr}
  {p : Placement} {ram : Addr → Prop} {trace : List Discv5.Zero.RISCV64.Access}

structure ZeroMap (layout : TranslatedMemory) (p : Placement) (base : Addr) (s : CPU) : Prop where
  address : ∀ a, p.physical a = layout.backing a
  text : ∀ a, (Discv5.Zero.RISCV64.code base).Contains a → layout.observed a
  data : ∀ a, (zeroRegion s).Contains a → layout.observed a
  write : ∀ a, (zeroRegion s).Contains a → layout.owned (layout.backing a)
  exclusive : ∀ a, (zeroRegion s).Contains a → ∀ b, layout.observed b →
    layout.backing b = layout.backing a → b = a

theorem zero_output (v : VirtualState layout m s) : output m = zeroRegion s := by
  rw [output, (zero_params v).1, (zero_params v).2.1]
  rfl

theorem zero_backing (v : VirtualState layout m s) (entry : Entry p ram base m)
    {a : Addr} (hit : Backing p m a.toNat) :
    ∃ b, (zeroRegion s).Contains b ∧ a = p.physical b := by
  obtain ⟨i, bound, eq⟩ := hit
  refine ⟨pointer m + BitVec.ofNat 64 i, ?_, BitVec.eq_of_toNat_eq eq⟩
  rw [← zero_output v]
  exact zero_region_byte entry.outputValid bound

theorem zero_owned (v : VirtualState layout m s) (entry : Entry p ram base m)
    (run : Completed base m out trace) (geo : ZeroMap layout p base s) : RAMFrame layout.owned m out := by
  obtain ⟨_, frame, keep⟩ := _root_.RISCV64.discv5_zero.equal.memorySafety _ _ _ _ _ _ entry run
  refine ⟨?_,frame.present⟩
  intro a outside
  apply keep
  intro hit
  obtain ⟨b, inside, eq⟩ := zero_backing v entry hit
  rw [eq, geo.address] at outside
  exact outside (geo.write b inside)

theorem zero_view (v : VirtualState layout m s) (entry : Entry p ram base m)
    (run : Completed base m out trace) (geo : ZeroMap layout p base s) :
    VirtualState layout out (cleared s) := by
  refine ⟨zero_registers v entry run, ?_⟩
  intro a ha
  change _ = (clearMemory s).read8 a
  by_cases inside : (zeroRegion s).Contains a
  · have hit : (output m).Contains a := by rw [zero_output v]; exact inside
    have ref := (_root_.RISCV64.discv5_zero.equal.reference _ _ _ _ _ _ entry run).2 a hit
    unfold Discv5.Zero.reference virtualMemory at ref
    change (pointer m).toNat ≤ a.toNat ∧ a.toNat < (pointer m).toNat + (count m).toNat at hit
    rw [if_pos hit, geo.address] at ref
    rw [clear_byte _ inside]
    exact ref
  · obtain ⟨_, _, keep⟩ := _root_.RISCV64.discv5_zero.equal.memorySafety _ _ _ _ _ _ entry run
    have outside : ¬Backing p m (layout.backing a).toNat := by
      intro hit
      obtain ⟨b, owned, eq⟩ := zero_backing v entry hit
      rw [geo.address] at eq
      exact inside ((geo.exclusive b owned a ha eq).symm ▸ owned)
    rw [keep _ outside, Crypto.ARM64.Imported.read8_of_cell _ (clear_outside a inside)]
    exact v.ram a ha

theorem zero_peer (v : VirtualState layout m s) (geo : ZeroMap layout p base s)
    (peer : PeerWrite layout ram) : Discv5.Zero.RISCV64.PeerAddress p ram base m peer.physical := by
  refine ⟨peer.writable, ?_, ?_⟩
  · intro a hit
    rw [geo.address]
    exact (peer.apart _ (geo.text _ hit)).symm
  · intro a hit
    rw [zero_output v] at hit
    rw [geo.address]
    exact (peer.apart _ (geo.data _ hit)).symm

end Discv5.ENRDecode.RISCV64
