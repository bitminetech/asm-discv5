import ImportedProofs.Discv5HashX86_64.WrapperMemory

namespace Discv5.Hash.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (wordAddress)
open EthLib.Cryptography.Hash.Keccak (RC ROUNDS)

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

structure Entry (base sha keccak : Val) (shaWord keccakWord : UInt32) (s : Cpu) (n : Nat)
    (authority : Authority) : Prop where
  regions : WrapperRegions base sha keccak s n
  live : s.ms = none
  ip : s.rip = base
  forward : s.flags.df = false
  count : s.regs.get .rsi = BitVec.ofNat 64 n
  countBound : n ≤ 304
  link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
  wrapper : imageLoaded base s.mem shaWord keccakWord
  linked : CallRelocation base sha keccak shaWord keccakWord
  shaImage : Crypto.X86_64.ImageLoaded sha s.mem
  keccakImage : Crypto.Keccak256.X86_64.loaded keccak s
  keccakConstants : ∀ i : Fin ROUNDS,
    s.mem.readSize .q (wordAddress (keccak + 0x700#64) i.val) = RC[i].toBitVec
  readable : ∀ p, (scope s n base sha keccak).protected p → authority.readable p
  writable : ∀ p, (scope s n base sha keccak).exclusive p → authority.writable p
  executeWrapper : ∀ p, (wrapperBytes base).Contains p → authority.executable p
  executeSHA : ∀ p, (shaBytes sha).Contains p → authority.executable p
  executeKeccak : ∀ p, (keccakBytes keccak).Contains p → authority.executable p

theorem wrapper_pointer {base sha keccak : Val} {s : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) (i : Nat) (within : i < extent) :
    canonical (base + BitVec.ofNat 64 i) = true :=
  regions.canonicalData _ (.inl (.inr (.inr (.inl
    (caller_region_contains_offset _ regions.codeValid i within)))))

theorem sha_pointer {base sha keccak : Val} {s : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) : canonical sha = true := by
  have first := caller_region_contains_offset _ regions.shaValid 0 (by change 0 < Crypto.X86_64.image.size; decide +kernel)
  have ptr : (shaBytes sha).Contains sha := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using first
  exact regions.canonicalData sha (.inl (.inr (.inr (.inr (.inl ptr)))))

theorem keccak_pointer {base sha keccak : Val} {s : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) : canonical keccak = true := by
  have first := caller_region_contains_offset _ regions.keccakValid 0 (by change 0 < 1984; decide)
  have ptr : (keccakBytes keccak).Contains keccak := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using first
  exact regions.canonicalData keccak (.inl (.inr (.inr (.inr (.inr ptr)))))

theorem input_outside {base sha keccak : Val} {s : Cpu} {n : Nat}
    (regions : WrapperRegions base sha keccak s n) (i : Nat) (within : i < n) :
    392 ≤ (s.regs.get .rdi + BitVec.ofNat 64 i - localBase s).toNat :=
  external_local regions (.inl (caller_region_contains_offset _ regions.inputValid i within))

structure Prepared (base : Val) (shaWord keccakWord : UInt32) (initial dispatched : Cpu)
    (n : Nat) : Prop where
  prologue : DispatchTrace base initial setupInstructions (setup initial)
  copied : Observed base (setup initial)
    (repeatTrace (base + 56#64) (localBase initial + 24#64) (initial.regs.get .rdi) n ++
      [⟨base + 56#64, 2, none, none⟩]) {copiedCpu initial n with rip := base + 58#64}
  dispatch : DispatchTrace base {copiedCpu initial n with rip := base + 58#64}
    [move .rdi .rsp, move .rsi .rbx, testSelector, branchKeccak] dispatched
  atCall : dispatched.rip = base + BitVec.ofNat 64 (callOffset dispatched)
  live : dispatched.ms = none
  forward : dispatched.flags.df = false
  memory : dispatched.mem = copiedMemory initial n
  stack : dispatched.regs.get .rsp = localBase initial
  input : dispatched.regs.get .rdi = localBase initial
  output : dispatched.regs.get .rsi = initial.regs.get .rdx
  choice : selector dispatched = initial.regs.get .rcx
  code : imageLoaded base dispatched.mem shaWord keccakWord

theorem checked_preparation {base sha keccak : Val} {shaWord keccakWord : UInt32}
    {s : Cpu} {n : Nat} {authority : Authority} (entry : Entry base sha keccak shaWord keccakWord s n authority) :
    ∃ dispatched, Prepared base shaWord keccakWord s dispatched n := by
  have external (i : Nat) (within : i < extent) :
      392 ≤ (base + BitVec.ofNat 64 i - localBase s).toNat :=
    external_local entry.regions (.inr (.inr (.inl
      (caller_region_contains_offset _ entry.regions.codeValid i within))))
  obtain ⟨prologue, copied, code, live, forward, stack, output, flag⟩ :=
    prepare_and_copy base s n entry.countBound shaWord keccakWord entry.live entry.ip entry.forward entry.count
      entry.wrapper external (input_outside entry.regions)
  let before := {copiedCpu s n with rip := base + 58#64}
  obtain ⟨dispatched, run, pc, running, memory, sameStack, inputArg, outputArg, choice, direction⟩ :=
    fetched_dispatch base before shaWord keccakWord live rfl code (wrapper_pointer entry.regions 76 (by decide))
  exact ⟨dispatched, ⟨prologue, copied, run, pc, running, direction.trans forward, memory, sameStack.trans stack,
    inputArg.trans stack, outputArg.trans output, choice.trans flag, memory.symm ▸ code⟩⟩

end Discv5.Hash.X86_64
