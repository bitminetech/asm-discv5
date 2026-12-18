import Proofs.Discv5DeriveKeysRISCV64Physical

namespace Discv5.DeriveKeys.RISCV64

open LeanRV64D
open Crypto.RISCV64 Crypto.RISCV64.SailPort
open Discv5.Reseed.RISCV64 (TranslatedMemory PeerWrite PeerPlatform VirtualState SamePermission
  NativeEffects applyPeer applyPeer_sys applyPeer_frame applyPeer_view applyPeer_effects
  frame_widen nativeObservation nativeCopyObservation fetchGranules)
open Discv5.RISCV64.LinuxRAM (RAMFrame)
open Discv5.LogDistance.RISCV64 (Site)

set_option maxHeartbeats 3500000
set_option maxRecDepth 30000

variable {s t u v : CPU} {layout : LinkLayout} {base : Addr}
  {m n out : RegisterMachine} {tick : Nat}

variable {w : World} {env : w.Environment} {xs ys : List (List Access)}

open Discv5.Imported.Secp256k1ECDH.RISCV64 (instructions)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)

variable {log : Log} {c : Invocation layout} {secret : ByteArray}
  {piece : Piece} {ev : List Discv5.Copy.RISCV64.Access}

variable {l : Resources layout s} {k : Resources layout t}
  {a b : CPU}

open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open AES128GHASH.RV64 (octets)

def Invocation.Scheduled (c : Invocation layout) (env : c.Environment) (tick steps : Nat)
    (out : RegisterMachine) : Prop :=
  Physical env tick c.world.entered steps out ∧ out.regs.get? .PC = some (c.cpu.reg 1)

def World.byte (w : World) (out : RegisterMachine) (p : Addr) :=
  (out.mem[(w.memory.backing p).toNat]?).getD 0

def Invocation.keys (c : Invocation layout) (out : RegisterMachine) : List UInt8 :=
  (List.range 32).map fun i =>
    UInt8.ofBitVec (c.world.byte out ((buffers c.cpu).keys + BitVec.ofNat 64 i))

theorem Invocation.output (c : Invocation layout) (p : Addr)
    (hit : (buffers c.cpu).output.Contains p) : c.world.memory.observed p := by
  have access := c.wrapper.grants.output.bytes p hit
  apply c.world.covered
  exact .inr (.inl (by
    simp only [Arm64.Memory.canWrite, Arm64.Memory.allPerm, Bool.and_eq_true] at access
    exact access.1.1))

theorem Invocation.kept (c : Invocation layout) (live : Live c.world out s)
    (done : Completed c.cpu s) (p : Addr) (seen : c.world.memory.observed p)
    (outside : ¬ (stack c.cpu).Contains p)
    (untouched : s.reg 10 = 0 → ¬ (buffers c.cpu).output.Contains p) :
    c.world.byte out p = c.world.byte c.world.entered p :=
  (live.view.ram p seen).trans ((read8_of_cell p
    (done.outcome.outside _ outside untouched)).trans (c.world.entry.ram p seen).symm)

theorem Invocation.failure (c : Invocation layout) (live : Live c.world out s)
    (done : Completed c.cpu s) (failed : reference (inputs c.cpu) = none)
    (p : Addr) (hit : (buffers c.cpu).output.Contains p) :
    c.world.byte out p = c.world.byte c.world.entered p := by
  have result : s.reg 10 = BitVec.ofNat 64 (status (reference (inputs c.cpu))) := done.outcome.result
  rw [failed] at result
  have nz : s.reg 10 ≠ 0 := by rw [result]; decide
  exact c.kept live done p (c.output p hit)
    (fun inside => c.wrapper.geometry.buffersValid.distinct p ⟨inside, hit⟩)
    (fun zero => (nz zero).elim)

theorem Invocation.published (c : Invocation layout) (live : Live c.world out s)
    (done : Completed c.cpu s) (data : ByteArray)
    (ok : (reference (inputs c.cpu)).map encode = some data) :
    c.keys out = data.data.toList := by
  apply Eq.trans _ (done.outcome.bytes data ok)
  unfold Invocation.keys octets
  apply List.map_congr_left
  intro i hit
  exact congrArg UInt8.ofBitVec (live.view.ram _ (c.output _
    (caller_region_contains_offset _ c.wrapper.geometry.buffersValid.keys i (List.mem_range.mp hit))))

theorem Invocation.saved (c : Invocation layout) (live : Live c.world out s)
    (done : Completed c.cpu s) (r : Reg)
    (reg : r ∈ savedRegs ∨ r = 2 ∨ r = 3 ∨ r = 4) :
    readGpr out r = readGpr c.world.entered r := by
  rw [live.view.regs.gprs, c.world.entry.regs.gprs]
  apply congrArg some
  rcases reg with saved | rfl | rfl | rfl
  · exact done.registers r saved
  · exact done.stack
  · exact done.gp
  · exact done.tp


end Discv5.DeriveKeys.RISCV64
