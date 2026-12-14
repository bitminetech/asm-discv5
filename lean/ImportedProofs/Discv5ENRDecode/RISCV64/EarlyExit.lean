import ImportedProofs.Discv5ENRDecode.RISCV64.Live

namespace Discv5.ENRDecode.RISCV64

open LeanRV64D LeanRV64D.Functions
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64
open Discv5.LogDistance.RISCV64 (Site Encoding)
open Discv5.RISCV64.LinuxRAM (RAMFrame mappedBytes)
open Crypto.AES128CTR.RISCV64 (validAES)

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000


open Crypto.Reference (ByteList)
open Crypto.Baseline (Region)
open Discv5.StoreBE.RISCV64 (Placement)

variable {layout : TranslatedMemory} {ram : Addr → Prop} {m start out : RegisterMachine}
  {s t : CPU} {linked : LinkedImage} {size : Nat} {input : ByteList}
  {peers : List (Option (PeerWrite layout ram))}

structure Exit (s t : CPU) (status : Addr) : Prop where
  returned : t.pc = s.reg 1
  stack : t.reg 2 = s.reg 2
  code : t.reg 10 = status
  kept : ∀ r ∈ saveRegisters, t.reg r = s.reg r
  writes : ∀ a, ¬(outputBuffer s).Contains a → ¬(stackBuffer s).Contains a →
    t.mem.cells a = s.mem.cells a

theorem early_capacity (b : Buffers s input size) (h : GuardAccess linked s) (small : size < 10240)
    (platform : DecoderPlatform layout ram start s) (view : VirtualState layout start s)
    (ticks : peers.length = 37) :
    ∃ out t, NativeLocal layout ram linked start peers (smallEvents linked s) out ∧
      Live layout ram start s out t ∧ Exit s t (outcomeStatus (reference size input.bytes)) ∧
      ∀ a, ¬(stackBuffer s).Contains a → t.mem.cells a = s.mem.cells a := by
  obtain ⟨path, abi, status, memory⟩ := short_return h (b.threshold.mpr small)
  obtain ⟨out, native, live⟩ := path.scheduled platform (.first view) ticks
  rw [capacity_reference small]
  have kept (a : Addr) (outside : ¬(stackBuffer s).Contains a) :
      (smallResult linked s).mem.cells a = s.mem.cells a := by
    rw [memory]
    exact b.saved_outside outside
  exact ⟨_, _, native, live, ⟨abi.pc, abi.stack, status, abi.restored, fun a _ => kept a⟩, kept⟩

def rejectEvents (linked : LinkedImage) (s : CPU) (n : Nat) :=
  lengthEvents linked s n ++ invalidEvents linked (afterLength linked s n)

theorem early_length (b : Buffers s input size) (enough : 10240 ≤ size)
    (bad : ¬ (0 < input.bytes.size ∧ input.bytes.size ≤ 300))
    (call : AtZero linked s t) (apart : (imageRegion linked).Disjoint (outputBuffer s))
    (platform : DecoderPlatform layout ram start s) (here : Live layout ram start s m (cleared t))
    (ticks : peers.length = lengthTicks input.bytes.size + 16) :
    ∃ out u, NativeLocal layout ram linked m peers (rejectEvents linked (cleared t) input.bytes.size) out ∧
      Live layout ram start s out u ∧ Exit s u (outcomeStatus (reference size input.bytes)) ∧
      u.mem = (cleared t).mem := by
  have a := length_start b call apart
  obtain ⟨path, abi, status, mem⟩ := invalid_return a.image (a.pc.trans (if_neg bad))
    ((zero_frame call b).keep a.sp a.memory) b.even
  obtain ⟨out, native, live⟩ := (a.path.thenRun path).scheduled platform here ticks
  rw [length_reference enough bad]
  refine ⟨_, _, native, live, ⟨abi.pc, abi.stack, status, abi.restored, ?_⟩, mem.trans a.memory⟩
  intro addr outside stack
  rw [mem, a.memory, zero_outside call outside, b.saved_outside stack]

theorem reject_trace (linked : LinkedImage) (n : Nat) (pc : s.pc = t.pc)
    (sp : s.reg 2 = t.reg 2) (ptr : s.reg 9 = t.reg 9) (count : lengthWord s = lengthWord t) :
    rejectEvents linked s n = rejectEvents linked t n := by
  have same : (Block.at60.out linked s).pc = (Block.at60.out linked t).pc := by
    rw [(length_load_shape linked s).1, (length_load_shape linked t).1, count, pc]
  have stack := (length_load_shape linked s).2.2.1.trans (sp.trans (length_load_shape linked t).2.2.1.symm)
  rw [rejectEvents, rejectEvents, length_trace linked n pc ptr count]
  congr 1
  apply invalid_trace
  · unfold afterLength
    split
    · exact same
    · rw [(length_limit_shape linked _).1, (length_limit_shape linked (Block.at60.out linked t)).1,
        (length_load_shape linked s).2.1, (length_load_shape linked t).2.1, count, same]
  · unfold afterLength
    split
    · exact stack
    · exact (length_limit_shape linked _).2.1.trans
        (stack.trans (length_limit_shape linked _).2.1.symm)

end Discv5.ENRDecode.RISCV64
