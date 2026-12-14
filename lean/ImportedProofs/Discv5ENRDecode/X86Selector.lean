import ImportedProofs.Discv5ENRDecode.X86LengthBound
import ImportedProofs.Discv5ENRDecode.X86TripleName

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

variable {base : Val} {layout : LinkLayout} {s t u : Cpu} {a : Authority} {off : Nat}
  {wire : ByteArray} {rows : Array Record}

set_option maxRecDepth 14000
set_option maxHeartbeats 3000000


variable {key value : Record}

open Portable (wireRowBytes)
open EthLib.Networking.Enr (KEY_ID KEY_IP KEY_IP6 KEY_UDP KEY_UDP6)

def pairDest2 (k : ByteArray) : Val :=
  if k = KEY_ID then 575 else if k = KEY_IP then 622 else 886

def pairDest3 (k : ByteArray) : Val :=
  if k = KEY_UDP then 675 else if k = KEY_IP6 then 737 else 886

def pairDest4 (k : ByteArray) : Val := if k = KEY_UDP6 then 786 else 886
def pairDest9 (k : ByteArray) : Val := if k = keySecp256k1 then 852 else 886

def selected (k : ByteArray) : Val :=
  if k = KEY_ID then 575 else if k = KEY_IP then 622 else if k = KEY_UDP then 675
  else if k = KEY_IP6 then 737 else if k = KEY_UDP6 then 786 else if k = keySecp256k1 then 852 else 886

theorem selected_length (k : ByteArray) {n : Nat} (len : k.size = n) :
    selected k = if n = 2 then pairDest2 k else if n = 3 then pairDest3 k
      else if n = 4 then pairDest4 k else if n = 9 then pairDest9 k else 886 := by
  subst n
  by_cases k0 : k = KEY_ID
  · subst k; decide +kernel
  by_cases k1 : k = KEY_IP
  · subst k; decide +kernel
  by_cases k2 : k = KEY_UDP
  · subst k; decide +kernel
  by_cases k3 : k = KEY_IP6
  · subst k; decide +kernel
  by_cases k4 : k = KEY_UDP6
  · subst k; decide +kernel
  by_cases k5 : k = keySecp256k1
  · subst k; decide +kernel
  simp [selected, pairDest2, pairDest3, pairDest4, pairDest9, k0, k1, k2, k3, k4, k5]

def choose2Events (base ptr : Val) (k : ByteArray) :=
  let first := twoByteEvents base ptr
  if k = KEY_ID then first else first ++ blockEvents base .at611 {r11 := namePtr base}

def Chosen (limit : Nat) (base : Val) (layout : LinkLayout) (a : Authority) (s t : Cpu) (off : Nat)
    (wire : ByteArray) (rows : Array Record) (key value : Record) (dest : Val) (expected : List Crypto.X86_64.Event) : Prop :=
  ∃ seen u, Limited limit (family base layout) a t seen u ∧ seen = expected ∧ ScanState s u a off wire rows ∧
    Dispatch base s u off key value ∧ u.regs.get .r15 = t.regs.get .r15 ∧ u.mem = t.mem ∧
    u.rip = base + dest

theorem ScanState.choose2 (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (names : NameMapping base layout a s)
    (pc : t.rip = base + 566#64) (image : loaded (chunks layout) base t)
    (table : loaded nameImage (namePtr base) t) (args : Dispatch base s t off key value)
    (fit : key.offset + key.length ≤ wire.size) (width : key.length = 2) :
    Chosen 100 base layout a s t off wire rows key value (pairDest2 (wireRowBytes wire key))
      (choose2Events base (keyAddress s off key) (wireRowBytes wire key)) := by
  obtain ⟨_, ⟨first, firstBound⟩, firstEq, state, next, bytes, here⟩ := r.two_byte h names pc image table args (by omega)
  have id : twoBytes 0x69 0x64 = KEY_ID := by decide +kernel
  have ip : twoBytes 0x69 0x70 = KEY_IP := by decide +kernel
  simp only [is_id wire key width fit, id] at here
  simp only [pairDest2, choose2Events]
  split at here
  next yes => simp only [if_pos yes]; exact ⟨_, _, ⟨first, by count_steps⟩, firstEq, state, next, rfl, rfl, here⟩
  next no =>
    obtain ⟨last, done, final, dest⟩ := state.ip_test names here
      (first.keeps_code ⟨h.code.code, h.code.separate⟩ image) h.code (first.keeps_code names.code table)
      next bytes width fit
    simp only [if_neg no]
    rw [ip] at dest
    have lastEq : parentTrace Block.at611.ops (identifierTest t) =
        blockEvents base .at611 {r11 := namePtr base} := trace611 state.regs.live rfl here next.names
    refine ⟨_, _, ⟨first.append last, by count_steps⟩, by rw [firstEq, lastEq], done, final, rfl, rfl, ?_⟩
    split at dest
    next yes => simp only [if_pos yes]; exact dest
    next bad => rw [if_neg bad]; exact dest

end Discv5.ENRDecode.X86_64
