import ImportedProofs.Discv5ENRDecode.X86ScanResult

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

def pointPtr (s : Cpu) := s.regs.get .rsi + 376#64
def countRead (t : Cpu) := loadWord t .rax .rsp 16 5
def countOut (t : Cpu) := storeWord (countRead t) .r12 128 .rax 8
def pointSetup (t : Cpu) := moveAddress (moveAddress (countOut t) .rdi .r12 32 5) .rsi .rbp 376 7

theorem ScanState.point_setup (r : ScanState s t a off wire rows)
    (ctx : ScanContext base layout a s extent off wire) (img : ScanImages base layout t)
    (pc : t.rip = base + 929#64) :
    LinkedReplay (family base layout) a t (parentTrace Block.at929.ops t) (pointSetup t) ∧
    ScanState s (pointSetup t) a off wire rows ∧ (pointSetup t).rip = base + 954#64 ∧
    (pointSetup t).regs.get .rdi = compressedPtr s ∧ (pointSetup t).regs.get .rsi = pointPtr s ∧
    (pointSetup t).mem = outputWrite s t.mem 128 (localRead s t.mem 16) ∧
    publishedKey s (pointSetup t).mem = publishedKey s t.mem := by
  have sp : t.regs.get .rsp = localBase s := r.regs.stack
  have out : t.regs.get .r12 = outputBase s := r.regs.output
  have read := run_load a t .rax .rsp 16 5 r.regs.live (by
    rw [sp]; exact ctx.table.load 16 (by decide))
  have store := run_store a _ .r12 128 .rax 8 read.live (by
    change DataPermitted a ⟨true, t.regs.get .r12 + 128, 8⟩
    rw [out]; exact ctx.output.write 128 8 (by decide))
  have key := run_lea a _ .rdi .r12 32 5 store.live
  have point := run_lea a _ .rsi .rbp 376 7 key.live
  have run : Run a t Block.at929.ops (pointSetup t) := read.append (store.append (key.append point))
  have mem : (pointSetup t).mem = outputWrite s t.mem 128 (localRead s t.mem 16) := by
    simp (config := {decide := true}) only [pointSetup, moveAddress, countOut, countRead, storeWord, loadWord,
      Regs.get_set_ne, Regs.get_set_same, sp, out]
    rfl
  have c : ChangesOnly t.mem (pointSetup t).mem (outputBase s + BitVec.ofNat 64 128) 8 := by
    rw [mem]; exact changes_word _ _ _
  obtain ⟨frame, bytes⟩ := c.output ctx.mapping.toCountRights ctx.output (by decide)
  have saved : FieldFrame s off wire t.mem (pointSetup t).mem :=
    ⟨frame, bytes, c.same_word (by decide) (by decide : 72 + 8 ≤ 3208) (by decide)⟩
  refine ⟨run.replay (b := .at929) pc img.parent ctx.mapping.code,
    saved.scan (u := pointSetup t) r ⟨r.regs.live, r.regs.forward, r.regs.stack,
      r.regs.input, r.regs.scratch, r.regs.output⟩ rfl rfl, ?_, ?_, ?_, mem,
    sameKey (c.subrange (by decide) (by decide : 32 + 33 ≤ 3208) (by decide))⟩
  · simp only [pointSetup, moveAddress, countOut, storeWord, countRead, loadWord, pc, BitVec.add_assoc]; rfl
  · change t.regs.get .r12 + 32 = _
    rw [out]; rfl
  · change t.regs.get .rbp + 376 = _
    rw [r.regs.scratch]; rfl

end Discv5.ENRDecode.X86_64
