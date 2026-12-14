import ImportedProofs.Discv5ENRDecode.X86ContentSize

namespace Discv5.ENRDecode.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset)
open Crypto.Poly1305.X86_64 (CodeAuthority DataPermitted DataGrants)
open Crypto.X86_64 (savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (parentTrace)
open Discv5.Imported.Secp256k1LiftX.X86_64 (returnPC Returned)

open Rlp.Reference (Record recordAt)
open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000



variable {i n extent : Nat} {v : Cpu} {key value : Record}

open Rlp.Reference (WellFormed)

variable {prev : Option Record} {flags : Val}

open Discv5.Baseline (Region)
open Discv5.Copy.X86_64 (Observation readBytes)
open Crypto.X86_64 (Event)
open EthLib.Networking.Enr (Enr)

variable {sig : Record} {src dst : Val} {events : List Observation} {record : Enr} {point : ByteArray}

def storeContentSize (t : Cpu) := storeWord (sizeComputed t) .rsp 8 .rax 5
def headerSetup (t : Cpu) :=
  setImmediate (copyReg (moveAddress (storeContentSize t) .rdi .rbp 72 4) .rsi .rax) .rdx 192 5

structure ContentReady (s t : Cpu) (wire : ByteArray) (rows : Array Record) : Prop where
  start : t.regs.get .r15 = BitVec.ofNat 64 (contentStart rows)
  length : localRead s t.mem 8 = BitVec.ofNat 64 (contentSize wire rows)
  destination : t.regs.get .rdi = contentPtr s
  size : t.regs.get .rsi = BitVec.ofNat 64 (contentSize wire rows)
  tag : t.regs.get .rdx = 192#64

theorem ScanState.content_setup (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (pc : t.rip = base + 1020#64)
    (parsed : Discv5.RLPDecode.reference .enr wire = .ok rows)
    (shape : Portable.acceptedPrefix wire rows) :
    LinkedReplay (family base layout) a t (parentTrace Block.at1020.ops t) (headerSetup t) ∧
    (headerSetup t).rip = base + 1061#64 ∧ ContentReady s (headerSetup t) wire rows ∧
    (headerSetup t).mem = localWrite s t.mem 8 (BitVec.ofNat 64 (contentSize wire rows)) := by
  obtain ⟨first, start, size⟩ := r.compute_size ctx.table parsed shape ctx.small
  have sp : (sizeComputed t).regs.get .rsp = localBase s := r.regs.stack
  have save := run_store a (sizeComputed t) .rsp 8 .rax 5 first.live (by
    rw [sp]; exact ctx.table.write 8 (by decide))
  have dst := run_lea a (storeContentSize t) .rdi .rbp 72 4 save.live
  have len := run_copyReg a _ .rsi .rax dst.live
  have tag := run_small a _ .rdx 192 len.live (by intro; rfl)
  have run : Run a t Block.at1020.ops (headerSetup t) :=
    first.append (save.append (dst.append (len.append tag)))
  have mem : (headerSetup t).mem = localWrite s t.mem 8 (BitVec.ofNat 64 (contentSize wire rows)) := by
    simp only [headerSetup, setImmediate, copyReg, moveAddress, storeContentSize, storeWord, sp, size]; rfl
  refine ⟨run.replay (b := .at1020) pc img.parent ctx.mapping.code, ?_, ⟨start, ?_, ?_, size, rfl⟩, mem⟩
  · simp only [headerSetup, setImmediate, copyReg, moveAddress, storeContentSize, storeWord,
      sizeComputed, subReg, endLoaded, addRootLength, loadWord, startLoaded, afterSignature,
      offsetOfSignature, signatureRow, pc, BitVec.add_assoc]; rfl
  · rw [mem, local_self]
  · change t.regs.get .rbp + 72#64 = _
    rw [r.regs.scratch]; rfl

end Discv5.ENRDecode.X86_64
