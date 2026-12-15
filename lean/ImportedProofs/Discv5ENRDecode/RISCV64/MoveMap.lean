import ImportedProofs.Discv5ENRDecode.RISCV64.MoveEntry

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Discv5.Baseline (Region)
open Discv5.Copy.RISCV64 (Entry Call output input codeRegion Kept pointer sourcePointer count link
  outputBacking LinuxBoundary virtualMemory imageBytes publicTrace)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out : RegisterMachine}
  {s u v : CPU} {linked : LinkedImage} {site n : Nat} {p : CopyLayout}
  {src dst : Addr} {events : List Discv5.Copy.RISCV64.Access}
  {peers : List (Option (PeerWrite layout ram))}

open Discv5.SendWhoareyou.RISCV64 (zero_region_byte)

theorem MoveArgs.backing (args : MoveArgs linked site src dst n u) (view : VirtualState layout m u)
    {a : Addr} (hit : outputBacking p m a.toNat) :
    ∃ b, (Region.mk dst n).Contains b ∧ a = p.physical b := by
  obtain ⟨ptr, _, len, _⟩ := args.params view
  obtain ⟨i, bound, eq⟩ := hit
  rw [output] at bound
  change i < (count m).toNat at bound
  rw [len] at bound
  rw [ptr] at eq
  exact ⟨_, zero_region_byte args.destination bound, BitVec.eq_of_toNat_eq eq⟩

theorem MoveMap.owned (geo : MoveMap layout ram p linked src dst n)
    (args : MoveArgs linked site src dst n u) (view : VirtualState layout m u)
    (a : Addr) (hit : outputBacking p m a.toNat) : layout.owned a := by
  obtain ⟨b, inside, eq⟩ := args.backing view hit
  rw [eq, geo.address]
  exact geo.write b inside

theorem MoveMap.outside (geo : MoveMap layout ram p linked src dst n)
    (args : MoveArgs linked site src dst n u) (view : VirtualState layout m u)
    (a : Addr) (ha : layout.observed a) (away : ¬(Region.mk dst n).Contains a) :
    ¬outputBacking p m (layout.backing a).toNat := by
  intro hit
  obtain ⟨b, inside, eq⟩ := args.backing view hit
  rw [geo.address] at eq
  exact away ((geo.exclusive b inside a ha eq).symm ▸ inside)

theorem MoveMap.peer (geo : MoveMap layout ram p linked src dst n)
    (args : MoveArgs linked site src dst n u) (view : VirtualState layout m u)
    (w : PeerWrite layout ram) : CopyPeerAuthority p (copyAddress linked) m w := by
  refine ⟨geo.ordinary _ w.writable, ?_, ?_, ?_⟩
  · intro a hit
    rw [geo.address]
    exact w.apart _ (geo.text _ hit)
  · intro a hit
    obtain ⟨_, address, len, _⟩ := args.params view
    rw [input, address, len] at hit
    rw [geo.address]
    exact w.apart _ (geo.read _ hit)
  · intro hit
    obtain ⟨b, inside, eq⟩ := args.backing view hit
    rw [geo.address] at eq
    exact w.apart b (geo.data _ inside) eq.symm

end Discv5.ENRDecode.RISCV64
