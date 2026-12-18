import ImportedProofs.Secp256k1ECDH.X86_64.Peer
import ImportedProofs.Secp256k1PublicKey.Encoding

namespace Discv5.Imported.Secp256k1ECDH.X86_64

open Secp256k1PublicKey (order validScalar)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event byteView)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.X86_64.Linked (LinkedReplay CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants execute_append)
open Crypto.P256.PointLoad.X86_64 (limbs)
open Crypto.Kzg.FrFromDigest (digestWords)

def scalarCode : List Instr := readScalar ++ [orderAddress] ++ compareModulus ++ gateCode

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
theorem scalar_checked : checkFragment 0x2f scalarCode = true := by decide +kernel

def readKey (s : Cpu) : Cpu := execute readScalar s
def atCompare (s : Cpu) : Cpu := step orderAddress (readKey s)
def dispatched (s : Cpu) : Cpu := execute (compareModulus ++ gateCode) (atCompare s)

structure ScalarMemory (base : Val) (s : Cpu) (a : Authority) : Prop where
  pc : s.rip = base + 0x2f#64
  live : s.ms = none
  loaded : loaded instructions base s
  code : CodeAuthority instructions base a
  grants : DataGrants a scalarCode s
  rejectCanonical : canonical (base + 0x135#64) = true
  orderValue : (modulusWordsAt (atCompare s)).value = order

structure ScalarChecked (base : Val) (s t : Cpu) : Prop where
  rip : t.rip = base + (if validScalar (digestWords (byteView s.mem) (s.regs.get .rbp)).value then 0x8a#64 else 0x135#64)
  memory : t.mem = s.mem
  stack : t.regs.get .rsp = s.regs.get .rsp
  output : t.regs.get .r12 = s.regs.get .r12
  scalar : limbs t = digestWords (byteView s.mem) (s.regs.get .rbp)
  status : t.regs.get .rax = 4#64
  live : t.ms = none

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
theorem scalar_replay {base : Val} {s : Cpu} {a : Authority}
    (h : ScalarMemory base s a) :
    LinkedReplay (familyAt base) a s (publicEvents scalarCode s) (dispatched s) ∧
      (publicEvents scalarCode s).length = 25 ∧ ScalarChecked base s (dispatched s) := by
  have read := read_scalar s h.live
  have order := order_address (readKey s) (read.live.trans h.live)
  have comparePC : (atCompare s).rip = base + 0x52#64 := by
    rw [show (atCompare s).rip = _ from order.pc, show (readKey s).rip = _ from read.pc,
      h.pc]
    simp [BitVec.add_assoc]
  have target : canonical ((atCompare s).rip + 227#64) = true := by
    simpa only [comparePC, BitVec.add_assoc, BitVec.reduceAdd] using h.rejectCanonical
  obtain ⟨pc, mem, sp, scalar, status, live⟩ :=
    validation_effect (atCompare s) (order.live.trans (read.live.trans h.live)) h.orderValue target
  have captured : limbs (atCompare s) = digestWords (byteView s.mem) (s.regs.get .rbp) := by
    simp only [limbs, atCompare, order.regs _ (by decide : GPR.r8 ≠ .rdx), order.regs _ (by decide : GPR.r9 ≠ .rdx),
      order.regs _ (by decide : GPR.r10 ≠ .rdx), order.regs _ (by decide : GPR.r11 ≠ .rdx)]
    change limbs (execute readScalar s) = _
    exact read.scalar
  have model : execute scalarCode s = dispatched s := by
    simp only [scalarCode, dispatched, execute_append, atCompare, readKey]
    rfl
  have active : (execute scalarCode s).ms = none := by rw [model]; exact live
  obtain ⟨run, count⟩ := wrapper_fragment_traced scalar_checked h.pc
    h.loaded h.code h.grants active
  rw [model] at run
  refine ⟨run, count.trans (by decide +kernel), ?_⟩
  refine ⟨?_, mem.trans (order.memory.trans read.mem), ?_, ?_,
    scalar.trans captured, status, live⟩
  · rw [show (dispatched s).rip = _ from pc, captured, comparePC]
    split <;> simp [BitVec.add_assoc]
  · refine sp.trans ((order.regs .rsp (by decide)).trans (read.regs .rsp (by decide) (by decide)
      (by decide) (by decide)))
  · exact (validation_output _ (order.live.trans (read.live.trans h.live)) target).trans
      ((order.regs .r12 (by decide)).trans (read.regs .r12 (by decide) (by decide)
        (by decide) (by decide)))

end Discv5.Imported.Secp256k1ECDH.X86_64
