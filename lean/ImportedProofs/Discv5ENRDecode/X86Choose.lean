import ImportedProofs.Discv5ENRDecode.X86Selector

import ImportedProofs.Discv5ENRDecode.X86TraceOptional
import ImportedProofs.Discv5ENRDecode.X86TraceFlags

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

def choose3Events (base ptr : Val) (k : ByteArray) :=
  let both := threeReadEvents base ptr ++ blockEvents base .at667 {r11 := namePtr base}
  if k = KEY_UDP then both else both ++ blockEvents base .at727 {r11 := namePtr base}

def choose4Events (base ptr : Val) :=
  blockEvents base .at778 {rsi := ptr, r11 := namePtr base}

def choose9Events (base ptr : Val) (wire : ByteArray) (key : Record) :=
  let first := blockEvents base .at833 {rsi := ptr, r11 := namePtr base}
  if matchesName .q (wireBits wire key.offset 8) 24 then
    first ++ blockEvents base .at842 {rsi := ptr, r11 := namePtr base}
  else first

theorem ScanState.choose3 (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (names : NameMapping base layout a s)
    (pc : t.rip = base + 657#64) (image : loaded (chunks layout) base t)
    (table : loaded nameImage (namePtr base) t) (args : Dispatch base s t off key value)
    (fit : key.offset + key.length ≤ wire.size) (width : key.length = 3) :
    Chosen 40 base layout a s t off wire rows key value (pairDest3 (wireRowBytes wire key))
      (choose3Events base (keyAddress s off key) (wireRowBytes wire key)) := by
  have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨h.code.code, h.code.separate⟩
  obtain ⟨_, ⟨first, firstBound⟩, firstEq, state, next, jump, bits⟩ := r.three_read pc image h.code args (by omega)
  obtain ⟨test, ready, again, data, here⟩ := state.udp_name names jump (first.keeps_code keep image)
    h.code (first.keeps_code names.code table) next bits width fit
  have both := first.append test
  have udp : byteString [0x75,0x64,0x70] = KEY_UDP := by decide +kernel
  have ip : byteString [0x69,0x70,0x36] = KEY_IP6 := by decide +kernel
  rw [udp] at here
  have testEq : parentTrace Block.at667.ops (thirdReady t) =
      blockEvents base .at667 {r11 := namePtr base} := trace667 state.regs.live rfl jump next.names
  simp only [pairDest3, choose3Events]
  split at here
  next yes => simp only [if_pos yes]; exact ⟨_, _, ⟨both, by count_steps⟩, by rw [firstEq, testEq], ready, again, rfl, rfl, here⟩
  next no =>
    obtain ⟨last, done, final, dest⟩ := ready.ip6_name names here (both.keeps_code keep image)
      h.code (both.keeps_code names.code table) again data width fit
    simp only [if_neg no]
    rw [ip] at dest
    have lastEq : parentTrace Block.at727.ops (udpName (thirdReady t)) =
        blockEvents base .at727 {r11 := namePtr base} := trace727 ready.regs.live rfl here again.names
    refine ⟨_, _, ⟨both.append last, by count_steps⟩, by rw [firstEq, testEq, lastEq], done, final, rfl, rfl, ?_⟩
    split at dest
    next yes => simp only [if_pos yes]; exact dest
    next bad => rw [if_neg bad]; exact dest

theorem ScanState.choose4 (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (names : NameMapping base layout a s)
    (pc : t.rip = base + 778#64) (image : loaded (chunks layout) base t)
    (table : loaded nameImage (namePtr base) t) (args : Dispatch base s t off key value)
    (fit : key.offset + key.length ≤ wire.size) (width : key.length = 4) :
    Chosen 40 base layout a s t off wire rows key value (pairDest4 (wireRowBytes wire key))
      (choose4Events base (keyAddress s off key)) := by
  obtain ⟨first, state, next, here⟩ := r.four_name names pc image h.code table args (by omega)
  have udp : byteString [0x75,0x64,0x70,0x36] = KEY_UDP6 := by decide +kernel
  simp only [four_match width fit, udp] at here
  refine ⟨_, _, ⟨first, by count_steps⟩, trace778 r.regs.live rfl pc args.keyArgs.ptr args.names,
    state, next, rfl, rfl, ?_⟩
  unfold pairDest4
  split at here
  next yes => simp only [if_pos yes]; exact here
  next no => simp only [if_neg no]; exact here

theorem ScanState.choose9 (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (names : NameMapping base layout a s)
    (pc : t.rip = base + 833#64) (image : loaded (chunks layout) base t)
    (table : loaded nameImage (namePtr base) t) (args : Dispatch base s t off key value)
    (fit : key.offset + key.length ≤ wire.size) (width : key.length = 9) :
    Chosen 40 base layout a s t off wire rows key value (pairDest9 (wireRowBytes wire key))
      (choose9Events base (keyAddress s off key) wire key) := by
  obtain ⟨first, state, next, here⟩ := r.eight_name names pc image h.code table args (by omega)
  have secp : byteString (secpPrefix ++ [0x31]) = keySecp256k1 := by decide +kernel
  have valid := nine_match width fit
  rw [secp] at valid
  have firstEq : parentTrace Block.at833.ops t =
      blockEvents base .at833 {rsi := keyAddress s off key, r11 := namePtr base} :=
    trace833 r.regs.live rfl pc args.keyArgs.ptr args.names
  simp only [pairDest9, choose9Events]
  split at here
  next firstEight =>
    obtain ⟨last, done, final, dest⟩ := state.ninth_name names here
      (first.keeps_code ⟨h.code.code, h.code.separate⟩ image) h.code (first.keeps_code names.code table)
      next (by omega)
    have lastEq : parentTrace Block.at842.ops (eightName t) =
        blockEvents base .at842 {rsi := keyAddress s off key, r11 := namePtr base} :=
      trace842 state.regs.live rfl here next.keyArgs.ptr next.names
    refine ⟨_, _, ⟨first.append last, by count_steps⟩, by rw [if_pos firstEight, firstEq, lastEq], done, final, rfl, rfl, ?_⟩
    split at dest
    next yes => rw [if_pos (valid.mp ⟨firstEight, yes⟩)]; exact dest
    next no => rw [if_neg (fun h => no (valid.mpr h).2)]; exact dest
  next no =>
    rw [if_neg (fun h => no (valid.mpr h).1)]
    exact ⟨_, _, ⟨first, by count_steps⟩, by rw [if_neg no, firstEq], state, next, rfl, rfl, here⟩

end Discv5.ENRDecode.X86_64
