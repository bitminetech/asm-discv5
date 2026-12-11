import ImportedProofs.Discv5HashX86_64.Placement

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Discv5.Copy.X86_64 (readBytes readBytes_length writeBytes_frame)
open Crypto.Keccak256 (wordAddress)
open Crypto.Keccak256.X86_64 (loaded)
open EthLib.Cryptography.Hash.Keccak (RC ROUNDS)

set_option maxRecDepth 32768
set_option maxHeartbeats 3000000

theorem copied_exterior (s : Cpu) (n : Nat) (bound : n ≤ 304) (live : s.ms = none)
    (p : Val) (outside : 392 ≤ (p - localBase s).toNat) :
    (copiedMemory s n).read p = s.mem.read p := by
  unfold copiedMemory
  rw [writeBytes_frame]
  · exact setup_outside s live p outside
  · intro i within eq
    rw [readBytes_length] at within
    rw [eq, BitVec.add_assoc, show (24#64 : Val) = BitVec.ofNat 64 24 from rfl, ← BitVec.ofNat_add,
      Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at outside
    omega

theorem pushed_exterior {base sha keccak : Val} {s : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) (live : s.ms = none)
    (bound : n ≤ 304) (ret p : Val) (outside : ¬(writableStack s).Contains p) :
    ((copiedMemory s n).writeSize .q (localBase s - 8#64) ret).read p = s.mem.read p := by
  have distance : 392 ≤ (p - localBase s).toNat :=
    caller_outside_delta _ (local_valid s regions.stackBelow) p
      (fun hit => outside (locals_inside regions.stackBelow hit))
  have ⟨valid, inside, _⟩ := childFrame s regions.stackBelow (by decide : 0 ≤ 504)
  have slot : (⟨localBase s - 8#64, 8⟩ : Region).Valid := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero, Nat.zero_add] using valid
  have pOutside : ¬(⟨localBase s - 8#64, 8⟩ : Region).Contains p := by
    intro hit
    apply outside
    exact inside p (by simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.sub_zero, Nat.zero_add] using hit)
  exact (push_before_byte_list _ _ _ p (caller_outside_delta _ slot p pOutside)).trans
    (copied_exterior s n bound live p distance)

theorem wrapper_image_transport {base : Val} {s t : Cpu} {shaWord keccakWord : UInt32}
    (loaded : imageLoaded base s.mem shaWord keccakWord)
    (same : ∀ i < extent, t.mem.read (base + BitVec.ofNat 64 i) = s.mem.read (base + BitVec.ofNat 64 i)) :
    imageLoaded base t.mem shaWord keccakWord := by
  unfold imageLoaded at loaded ⊢
  rw [← loaded]
  unfold readImage
  apply congrArg List.toArray
  apply List.map_congr_left
  intro i hi
  rw [same i (List.mem_range.mp hi)]

theorem pushed_sha_image {base sha keccak : Val} {s : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) (live : s.ms = none) (bound : n ≤ 304)
    (ret : Val) (image : Crypto.X86_64.ImageLoaded sha s.mem) :
    Crypto.X86_64.ImageLoaded sha ((copiedMemory s n).writeSize .q (localBase s - 8#64) ret) := by
  intro i hi
  have shared := caller_region_contains_offset _ regions.shaValid i hi
  change (shaBytes sha).Contains (sha + BitVec.ofNat 64 i) at shared
  rw [pushed_exterior regions live bound ret _ (fun h =>
      regions.separate _ (.inl h) (.inr (.inr (.inr (.inl shared)))))]
  exact image i hi

theorem pushed_keccak_image {base sha keccak : Val} {s cpu : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) (live : s.ms = none) (bound : n ≤ 304)
    (ret : Val) (memory : cpu.mem = (copiedMemory s n).writeSize .q (localBase s - 8#64) ret)
    (image : loaded keccak s) : loaded keccak cpu := by
  intro i hi
  have size : Crypto.Keccak256.byteLength Crypto.Keccak256.X86_64.instructions = 1792 := by decide +kernel
  rw [size] at hi
  have shared := caller_region_contains_offset _ regions.keccakValid i
    (by change i < 1984; omega)
  change (keccakBytes keccak).Contains (keccak + BitVec.ofNat 64 i) at shared
  change UInt8.ofBitVec (cpu.mem.read (keccak + BitVec.ofNat 64 i)) = _
  rw [memory, pushed_exterior regions live bound ret _ (fun h =>
      regions.separate _ (.inl h) (.inr (.inr (.inr (.inr shared)))))]
  exact image i (by rwa [size])

theorem pushed_keccak_constants {base sha keccak : Val} {s cpu : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) (live : s.ms = none) (bound : n ≤ 304)
    (ret : Val) (memory : cpu.mem = (copiedMemory s n).writeSize .q (localBase s - 8#64) ret)
    (constants : ∀ i : Fin ROUNDS, s.mem.readSize .q (wordAddress (keccak + 0x700#64) i.val) = RC[i].toBitVec) :
    ∀ i : Fin ROUNDS, cpu.mem.readSize .q (wordAddress (keccak + 0x700#64) i.val) = RC[i].toBitVec := by
  intro i
  refine (read_word_congr _ _ _ ?_).trans (constants i)
  intro j width
  rw [memory]
  apply pushed_exterior regions live bound ret
  intro hit
  have loc : wordAddress (keccak + 0x700#64) i.val + BitVec.ofNat 64 j =
        keccak + BitVec.ofNat 64 (0x700 + 8 * i.val + j) := by
    simp only [wordAddress, BitVec.ofNat_add, BitVec.add_assoc]
  have shared := caller_region_contains_offset _ regions.keccakValid (0x700 + 8*i.val+j) (by
    change 0x700 + 8 * i.val + j < 1984
    have within : i.val < 24 := i.isLt
    omega)
  rw [loc] at hit
  exact regions.separate _ (.inl hit) (.inr (.inr (.inr (.inr shared))))

end Discv5.Hash.X86_64
