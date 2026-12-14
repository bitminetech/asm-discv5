import ImportedProofs.Discv5ENRDecode.X86PublishList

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

open Rlp.Reference (Record)

def namePtr (base : Val) := base + BitVec.ofNat 64 keyTableOffset
def keyLea (t : Cpu) : Cpu :=
  {t with regs := t.regs.set .r11 (t.rip + 7#64 + 624#64), rip := t.rip + 7#64}

def byteBranch (t : Cpu) :=
  let c := keyLea (addReg (storeValue t) .r8 .r13 3)
  jumped (compared c (c.regs.get .rdx) 2 4) .ne 85 2

structure Dispatch (base : Val) (s t : Cpu) (off : Nat) (key value : Record) : Prop where
  keyArgs : KeyArguments s t off key
  payload : t.regs.get .r8 = keyAddress s off value
  size : t.regs.get .r9 = BitVec.ofNat 64 value.length
  names : t.regs.get .r11 = namePtr base

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000

theorem run_key_lea (a : Authority) (t : Cpu) (live : t.ms = none) :
    Run a t [⟨.lea .q .r11 {disp := 624, ripRel := true}, 7⟩] (keyLea t) := by
  refine ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, ?_, live⟩
  simp only [execute, List.foldl_cons, List.foldl_nil]
  rw [step_lea _ _ _ live rfl]
  simp [keyLea, Ea.offset, Value.writeView_q]

variable {n : Nat} {key value : Record}

theorem ScanState.byte_branch (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (o : OutputRights s a off wire)
    (pc : t.rip = base + 542#64) (image : loaded (chunks layout) base t)
    (regs : ValueRegisters s t n value) (room : n < 128) (args : KeyArguments s t off key)
    (small : key.length ≤ 300) :
    LinkedReplay (family base layout) a t (parentTrace Block.at542.ops t) (byteBranch t) ∧
    ScanState s (byteBranch t) a off wire rows ∧ Dispatch base s (byteBranch t) off key value ∧
    FieldFrame s off wire t.mem (byteBranch t).mem ∧
    (byteBranch t).mem = valueFields t.mem (pairPtr s n) (BitVec.ofNat 64 value.offset)
      (BitVec.ofNat 64 value.length) ∧
    (byteBranch t).rip = if key.length = 2 then base + 566#64 else base + 651#64 := by
  obtain ⟨write, frame, mem⟩ := write_value h o r.regs.live room regs.slot
  have add := run_add a _ .r8 .r13 3 write.live
  let c := keyLea (addReg (storeValue t) .r8 .r13 3)
  have lea := run_key_lea a _ add.live
  have here : c.rip = base + 560#64 := by
    simp only [c, keyLea, addReg, storeValue, storeField, pc, BitVec.add_assoc]; rfl
  have cmp := run_cmp_imm a c .rdx 2 4 lea.live
  have jump := run_jcc a _ .ne 85 2 cmp.live (by
    simp only [compared, here, BitVec.add_assoc]
    exact (h.code.code 651 (by rw [size_eq]; decide)).1)
  have all : Run a t Block.at542.ops (byteBranch t) := (((write.append add).append lea).append cmp).append jump
  have after : ParseRegisters s (byteBranch t) :=
    ⟨r.regs.live, r.regs.forward, r.regs.stack, r.regs.input, r.regs.scratch, r.regs.output⟩
  refine ⟨all.replay (b := .at542) pc image h.code, FieldFrame.scan (u := byteBranch t) frame r after rfl rfl,
    ⟨⟨args.ptr, args.width⟩, ?_, regs.width, ?_⟩, frame, ?_, ?_⟩
  · change t.regs.get .r8 + t.regs.get .r13 = _
    rw [regs.offset, r.payload, BitVec.add_comm]; rfl
  · change c.rip + 624#64 = _
    rw [here, BitVec.add_assoc]; rfl
  · rw [regs.offset, regs.width] at mem
    exact mem
  · have len : c.regs.get .rdx = BitVec.ofNat 64 key.length := args.width
    have eq : BitVec.ofNat 64 key.length = 2 ↔ key.length = 2 := by
      rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rfl
    change (jumped (compared c (c.regs.get .rdx) 2 4) .ne 85 2).rip = _
    simp only [jumped, compared, cmp_ne, len, ne_eq, eq, here, BitVec.add_assoc, ite_not]
    rfl

end Discv5.ENRDecode.X86_64
