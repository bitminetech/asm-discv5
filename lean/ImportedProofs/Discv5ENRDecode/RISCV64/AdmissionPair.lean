import ImportedProofs.Discv5ENRDecode.RISCV64.LengthPair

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
open Rlp.Reference (Record)
open EthLib.Networking.Enr (Enr)
open Discv5.IDVerify.RISCV64 (peerWindow peerWindow_length peerWindow_append)
variable {s t u v a : CPU} {linked : LinkedImage} {input : ByteList} {size : Nat} {rows : Array Record}
  {layout : TranslatedMemory} {ram : Addr → Prop} {m start mid out : RegisterMachine}
  {env : Nat → Option (PeerWrite layout ram)} {tick : Nat} {record : Enr} {key : ByteArray}
  {groups : List (List Access)} {d : Decision} {n : Nat}

open AES128GHASH.RV64 (octets)
open Discv5.Imported.Secp256k1Decompress.RISCV64 (stepBound)
open Discv5.Imported.Secp256k1Verify.RISCV64 (acceptedBound)

variable {x y : Lane linked input size} {i j k b : Nat} {l r : RegisterMachine} {tr tr' : Trace}
  {a' u' t' v' : CPU} {initial initial' : Memory}

open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

structure Loader (x : Lane linked input size) where
  view : VirtualState x.layout x.start x.s
  placement : Discv5.StoreBE.RISCV64.Placement
  zero : ZeroLoaded linked x.s.mem
  executable : x.s.mem.canExec (zeroAddress linked) 16 = true
  lease : ZeroLease linked x.s placement
  atlas : ZeroMap x.layout placement (zeroAddress linked) (zeroStart linked x.s)
  boundary : ∀ m, SystemRegistersAgree x.start m → RAMFrame x.ram x.start m →
    VirtualState x.layout m (zeroStart linked x.s) →
    Discv5.Zero.RISCV64.LinuxBoundary placement x.ram m (zeroAddress linked)
  parse : 10240 ≤ size → 0 < input.bytes.size ∧ input.bytes.size ≤ 300 → ParserHost x
  auth : 10240 ≤ size → 0 < input.bytes.size ∧ input.bytes.size ≤ 300 → AuthHost x

theorem Lane.separate (x : Lane linked input size) :
    (imageRegion linked).Disjoint (outputBuffer x.s) :=
  fun _ hit => write_excludes_exec x.s.mem (x.buffers.output.writes _ hit.2)
    (executable_byte (imageRegion linked) x.guard.resident.executable _ hit.1)

theorem Loader.stable (host : Loader x) (call : AtZero linked x.s t) : ZeroLoaded linked t.mem := by
  intro j fit
  rw [call.memory]
  have valid : (zeroCode linked).Valid := by
    unfold Crypto.Baseline.Region.Valid
    cases linked <;> decide +kernel
  have hit := caller_region_contains_offset _ valid j (by
    change j < 16
    exact Nat.lt_trans fit (by decide : Discv5.Zero.RISCV64.image.length < 16))
  have exec := executable_byte (zeroCode linked) host.executable _ hit
  have keep := x.buffers.saved_outside (fun h => write_excludes_exec x.s.mem (x.buffers.stack.writes _ h) exec)
  exact (read8_of_cell _ keep).trans (host.zero j fit)

def lengthBudget (linked : LinkedImage) := 12 + parseBudget linked

theorem Both.length (left : Loader x) (right : Loader y) (regs : x.s.regs = y.s.regs)
    (enough : 10240 ≤ size)
    (call : AtZero linked x.s (zeroStart linked x.s)) (call' : AtZero linked y.s (zeroStart linked y.s))
    (here : x.Here m (cleared (zeroStart linked x.s)))
    (here' : y.Here l (cleared (zeroStart linked y.s))) :
    Both x y i j m l (lengthBudget linked) := by
  have c := cleared_same regs call call'
  by_cases ok : 0 < input.bytes.size ∧ input.bytes.size ≤ 300
  · have p := length_start x.buffers call x.separate
    have q := length_start y.buffers call' y.separate
    obtain ⟨_, _, run, live, args, im⟩ := Lane.prepare enough ok call here p i
    obtain ⟨_, _, run', live', args', im'⟩ := Lane.prepare enough ok call' here' q j
    refine Both.prepend run run' (prepare_same c p q) (k := parseBudget linked) ?_
      (Both.parse (left.auth enough ok) (right.auth enough ok) regs (left.parse enough ok)
        (right.parse enough ok) ok call call' args args' im im' live live')
    change lengthTicks input.bytes.size + 8 + parseBudget linked ≤ 12 + parseBudget linked
    rw [lengthTicks, if_neg (Nat.ne_of_gt ok.1)]
  · refine ⟨_, ?_, Lane.badLength enough ok x.separate call here i, ?_⟩
    · change lengthTicks input.bytes.size + 16 ≤ lengthBudget linked
      unfold lengthBudget parseBudget lengthTicks
      split <;> omega
    · rw [reject_trace linked input.bytes.size c.pc c.sp c.record c.size]
      exact Lane.badLength enough ok y.separate call' here' j

def initialTrace (linked : LinkedImage) (s : CPU) : Trace :=
  .join (localTrace 26 (toZeroEvents linked s)) (.zero (zeroTrace linked (zeroStart linked s)))

theorem Lane.clear (host : Loader x) (enough : 10240 ≤ size) (i : Nat) :
    ∃ o, x.Path i x.start (initialTrace linked x.s) o ∧
      x.Here o (cleared (zeroStart linked x.s)) ∧ AtZero linked x.s (zeroStart linked x.s) := by
  have call := reach_zero x.guard (fun lt => Nat.not_lt.mpr enough (x.buffers.threshold.mp lt))
  obtain ⟨_, path, live⟩ := call.path.scheduled x.platform (.first host.view)
    (peerWindow_length x.env i 26)
  obtain ⟨o, fill, done⟩ := live.after_zero call host.placement host.lease host.atlas (host.stable call)
    (host.boundary _ live.system live.frame live.view) (peerWindow_length x.env (i + 26) 16042)
  exact ⟨o, .join (.single path) (.zero fill ⟨_, host.atlas⟩), done, call⟩

def decoderBound (linked : LinkedImage) := 16068 + lengthBudget linked

theorem Both.certified (left : Loader x) (right : Loader y) (regs : x.s.regs = y.s.regs) (i j : Nat) :
    Both x y i j x.start y.start (decoderBound linked) := by
  have sp : x.s.reg 2 = y.s.reg 2 := by simp only [CPU.reg, regs]
  have scratch : x.s.reg 11 = y.s.reg 11 := by simp only [CPU.reg, regs]
  have capacityEq := x.buffers.encodedSize.trans y.buffers.encodedSize.symm
  by_cases small : size < 10240
  · refine ⟨_, ?_, Lane.short left.view small i, ?_⟩
    · change 37 ≤ 16068 + lengthBudget linked
      omega
    · rw [short_trace x.guard y.guard sp scratch capacityEq]
      exact Lane.short right.view small j
  · have enough := Nat.le_of_not_lt small
    obtain ⟨_, path, live, call⟩ := Lane.clear left enough i
    obtain ⟨_, path', live', call'⟩ := Lane.clear right enough j
    have same : initialTrace linked x.s = initialTrace linked y.s := by
      have pc : (guarded linked x.s).pc = (guarded linked y.s).pc := by
        rw [x.guard.run.pc, y.guard.run.pc, capacityEq]
      unfold initialTrace toZeroEvents zeroTrace
      rw [guard_trace linked (x.guard.pc.trans y.guard.pc.symm) sp scratch, zero_trace linked pc,
        call.pointer, call'.pointer, call.count, call'.count]
      simp only [CPU.reg, regs]
    exact Both.prepend path path' same (Nat.le_refl (decoderBound linked))
      (Both.length left right regs enough call call' live live')

theorem Both.complete (left : Loader x) (right : Loader y) (regs : x.s.regs = y.s.regs) (i j : Nat) :
    ∃ tr, tr.steps ≤ decoderBound linked ∧
      (∃ out v, x.Path i x.start tr out ∧ Finished x out v) ∧
      (∃ out v, y.Path j y.start tr out ∧ Finished y out v) := by
  obtain ⟨tr,bound,⟨a,b,path,done⟩,⟨c,d,path',done'⟩⟩ := Both.certified left right regs i j
  exact ⟨tr,bound,⟨a,b,path.erase,done⟩,⟨c,d,path'.erase,done'⟩⟩

end Discv5.ENRDecode.RISCV64
