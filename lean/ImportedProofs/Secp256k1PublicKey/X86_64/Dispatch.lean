import ImportedProofs.Secp256k1PublicKey.X86_64.Fragment
import ImportedProofs.Secp256k1PublicKey.Encoding

namespace Discv5.Imported.Secp256k1PublicKey.X86_64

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

def dispatchCode : List Instr := enter ++ readScalar ++ [orderAddress] ++ compareModulus ++ gateCode

theorem dispatch_checked : checkFragment 0 dispatchCode = true := by decide +kernel

def entered (s : Cpu) : Cpu := execute enter s
def readKey (s : Cpu) : Cpu := execute readScalar (entered s)
def atCompare (s : Cpu) : Cpu := step orderAddress (readKey s)
def dispatched (s : Cpu) : Cpu := execute (compareModulus ++ gateCode) (atCompare s)

structure DispatchAdmission (base : Val) (s : Cpu) (a : Authority) : Prop where
  pc : s.rip = base
  live : s.ms = none
  loaded : loaded instructions base s
  code : CodeAuthority instructions base a
  grants : DataGrants a dispatchCode s
  rejectCanonical : canonical (base + 0x186#64) = true
  orderValue : (modulusWordsAt (atCompare s)).value = order
  inputKept : digestWords (byteView (entered s).mem) (s.regs.get .rdi) =
    digestWords (byteView s.mem) (s.regs.get .rdi)

structure Dispatched (base : Val) (s t : Cpu) : Prop where
  rip : t.rip = base + (if validScalar (decodePrivate (privateBytesAt (byteView s.mem)
    (s.regs.get .rdi))) then 0x71#64 else 0x186#64)
  memory : t.mem = (saveState s).mem
  stack : t.regs.get .rsp = s.regs.get .rsp - 344#64
  output : t.regs.get .rbp = s.regs.get .rsi
  scalar : limbs t = digestWords (byteView s.mem) (s.regs.get .rdi)
  status : t.regs.get .rax = 4#64
  live : t.ms = none

set_option maxRecDepth 22000 in
set_option maxHeartbeats 8000000 in
theorem dispatch_replay_traced {base : Val} {s : Cpu} {a : Authority}
    (h : DispatchAdmission base s a) :
    LinkedReplay (familyAt base) a s (publicEvents dispatchCode s) (dispatched s) ∧
      (publicEvents dispatchCode s).length = 34 ∧ Dispatched base s (dispatched s) := by
  have entry := enter_effect s h.live
  have read := read_scalar (entered s) (entry.live.trans h.live)
  have order := order_address (readKey s) (read.live.trans (entry.live.trans h.live))
  have comparePC : (atCompare s).rip = base + 0x39#64 := by
    rw [show (atCompare s).rip = _ from order.pc, show (readKey s).rip = _ from read.pc,
      show (entered s).rip = _ from entry.pc, h.pc]
    simp [BitVec.add_assoc]
  have target : canonical ((atCompare s).rip + 333#64) = true := by
    simpa only [comparePC, BitVec.add_assoc, BitVec.reduceAdd] using h.rejectCanonical
  obtain ⟨pc, mem, sp, scalar, status, live⟩ :=
    validation_effect (atCompare s) (order.live.trans (read.live.trans (entry.live.trans h.live))) h.orderValue target
  have captured : limbs (atCompare s) = digestWords (byteView s.mem) (s.regs.get .rdi) := by
    simp only [limbs, atCompare, order.regs _ (by decide : GPR.r8 ≠ .rdx), order.regs _ (by decide : GPR.r9 ≠ .rdx),
      order.regs _ (by decide : GPR.r10 ≠ .rdx), order.regs _ (by decide : GPR.r11 ≠ .rdx)]
    change limbs (execute readScalar (entered s)) = _
    rw [read.scalar, show (entered s).regs.get .rbx = _ from entry.scalar, h.inputKept]
  have model : execute dispatchCode s = dispatched s := by
    simp only [dispatchCode, dispatched, execute_append, atCompare, readKey, entered]
    rfl
  have active : (execute dispatchCode s).ms = none := by rw [model]; exact live
  obtain ⟨run, count⟩ := wrapper_fragment_traced dispatch_checked (by simpa using h.pc)
    h.loaded h.code h.grants active
  rw [model] at run
  refine ⟨run, count.trans (by decide +kernel), ?_⟩
  refine ⟨?_, mem.trans (order.memory.trans (read.mem.trans entry.memory)), ?_, ?_,
    scalar.trans captured, status, live⟩
  · rw [show (dispatched s).rip = _ from pc, captured, decode_private_at, comparePC]
    split <;> simp [BitVec.add_assoc]
  · refine sp.trans ((order.regs .rsp (by decide)).trans ((read.regs .rsp (by decide) (by decide)
      (by decide) (by decide)).trans entry.stack))
  · exact (validation_output _ (order.live.trans (read.live.trans (entry.live.trans h.live))) target).trans
      ((order.regs .rbp (by decide)).trans ((read.regs .rbp (by decide) (by decide)
        (by decide) (by decide)).trans entry.output))

theorem dispatch_replay {base : Val} {s : Cpu} {a : Authority}
    (h : DispatchAdmission base s a) :
    ∃ events, LinkedReplay (familyAt base) a s events (dispatched s) ∧
      events.length = 34 ∧ Dispatched base s (dispatched s) :=
  ⟨publicEvents dispatchCode s, dispatch_replay_traced h⟩

end Discv5.Imported.Secp256k1PublicKey.X86_64
