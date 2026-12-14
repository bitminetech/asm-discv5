import ImportedProofs.Discv5ENRDecode.X86Choose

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

def from9Events (base ptr : Val) (wire : ByteArray) (key : Record) :=
  let first := blockEvents base .at827 {}
  if key.length = 9 then first ++ choose9Events base ptr wire key else first

def from4Events (base ptr : Val) (wire : ByteArray) (key : Record) :=
  blockEvents base .at772 {} ++ (if key.length = 4 then choose4Events base ptr
    else from9Events base ptr wire key)

def from3Events (base ptr : Val) (wire : ByteArray) (key : Record) :=
  blockEvents base .at651 {} ++ (if key.length = 3 then choose3Events base ptr (wireRowBytes wire key)
    else from4Events base ptr wire key)

def selectEvents (base ptr : Val) (wire : ByteArray) (key : Record) :=
  if key.length = 2 then choose2Events base ptr (wireRowBytes wire key) else from3Events base ptr wire key

theorem Chosen.prepend {dest : Val} {trace front tail : List Crypto.X86_64.Event} {before after : Nat}
    (c : Chosen before base layout a s u off wire rows key value dest tail)
    (first : LinkedReplay (family base layout) a t trace u) (mem : u.mem = t.mem)
    (cursor : u.regs.get .r15 = t.regs.get .r15) (events : trace = front)
    (fits : trace.length + before ≤ after) :
    Chosen after base layout a s t off wire rows key value dest (front ++ tail) := by
  obtain ⟨_, _, ⟨last, bound⟩, seen, state, args, cur, memory, pc⟩ := c
  exact ⟨_, _, ⟨first.append last, by count_steps⟩, by rw [events, seen], state, args, cur.trans cursor, memory.trans mem, pc⟩

theorem ScanState.from9 (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (names : NameMapping base layout a s)
    (pc : t.rip = base + 827#64) (image : loaded (chunks layout) base t)
    (table : loaded nameImage (namePtr base) t) (args : Dispatch base s t off key value)
    (fit : key.offset + key.length ≤ wire.size) (small : wire.size ≤ 300) :
    Chosen 50 base layout a s t off wire rows key value
      (if key.length = 9 then pairDest9 (wireRowBytes wire key) else 886)
      (from9Events base (keyAddress s off key) wire key) := by
  simp only [from9Events]
  obtain ⟨first, state, next, here⟩ := r.nine_size pc image h.code args (by omega)
  have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨h.code.code, h.code.separate⟩
  have firstEq : parentTrace Block.at827.ops t = blockEvents base .at827 {} := trace827 r.regs.live rfl pc
  split at here
  next yes =>
    simp only [if_pos yes]
    exact (state.choose9 h names here (first.keeps_code keep image)
      (first.keeps_code names.code table) next fit yes).prepend first rfl rfl firstEq (by count_steps)
  next no =>
    simp only [if_neg no]
    exact ⟨_, _, ⟨first, by count_steps⟩, firstEq, state, next, rfl, rfl, here⟩

theorem ScanState.from4 (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (names : NameMapping base layout a s)
    (pc : t.rip = base + 772#64) (image : loaded (chunks layout) base t)
    (table : loaded nameImage (namePtr base) t) (args : Dispatch base s t off key value)
    (fit : key.offset + key.length ≤ wire.size) (small : wire.size ≤ 300) :
    Chosen 75 base layout a s t off wire rows key value
      (if key.length = 4 then pairDest4 (wireRowBytes wire key) else
       if key.length = 9 then pairDest9 (wireRowBytes wire key) else 886)
      (from4Events base (keyAddress s off key) wire key) := by
  simp only [from4Events]
  obtain ⟨first, state, next, here⟩ := r.four_size pc image h.code args (by omega)
  have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨h.code.code, h.code.separate⟩
  have firstEq : parentTrace Block.at772.ops t = blockEvents base .at772 {} := trace772 r.regs.live rfl pc
  split at here
  next yes =>
    simp only [if_pos yes]
    exact (state.choose4 h names here (first.keeps_code keep image)
      (first.keeps_code names.code table) next fit yes).prepend first rfl rfl firstEq (by count_steps)
  next no =>
    simp only [if_neg no]
    exact (state.from9 h names here (first.keeps_code keep image)
      (first.keeps_code names.code table) next fit small).prepend first rfl rfl firstEq (by count_steps)

theorem ScanState.from3 (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (names : NameMapping base layout a s)
    (pc : t.rip = base + 651#64) (image : loaded (chunks layout) base t)
    (table : loaded nameImage (namePtr base) t) (args : Dispatch base s t off key value)
    (fit : key.offset + key.length ≤ wire.size) (small : wire.size ≤ 300) :
    Chosen 100 base layout a s t off wire rows key value
      (if key.length = 3 then pairDest3 (wireRowBytes wire key) else
       if key.length = 4 then pairDest4 (wireRowBytes wire key) else
       if key.length = 9 then pairDest9 (wireRowBytes wire key) else 886)
      (from3Events base (keyAddress s off key) wire key) := by
  simp only [from3Events]
  obtain ⟨first, state, next, here⟩ := r.triple_size pc image h.code args (by omega)
  have keep : Crypto.X86_64.Linked.CodeAuthority (chunks layout) base a := ⟨h.code.code, h.code.separate⟩
  have firstEq : parentTrace Block.at651.ops t = blockEvents base .at651 {} := trace651 r.regs.live rfl pc
  split at here
  next yes =>
    simp only [if_pos yes]
    exact (state.choose3 h names here (first.keeps_code keep image)
      (first.keeps_code names.code table) next fit yes).prepend first rfl rfl firstEq (by count_steps)
  next no =>
    simp only [if_neg no]
    exact (state.from4 h names here (first.keeps_code keep image)
      (first.keeps_code names.code table) next fit small).prepend first rfl rfl firstEq (by count_steps)

theorem ScanState.select_name (r : ScanState s t a off wire rows)
    (h : CountRights base layout a s wire) (names : NameMapping base layout a s)
    (pc : t.rip = if key.length = 2 then base + 566#64 else base + 651#64)
    (image : loaded (chunks layout) base t) (table : loaded nameImage (namePtr base) t)
    (args : Dispatch base s t off key value)
    (fit : key.offset + key.length ≤ wire.size) (small : wire.size ≤ 300) :
    Chosen 100 base layout a s t off wire rows key value (selected (wireRowBytes wire key))
      (selectEvents base (keyAddress s off key) wire key) := by
  simp only [selectEvents]
  have len : (wireRowBytes wire key).size = key.length := by
    rw [wireRowBytes, ByteArray.size_extract, Nat.min_eq_left fit, Nat.add_sub_cancel_left]
  rw [selected_length _ len]
  split at pc
  next yes => simp only [if_pos yes]; exact r.choose2 h names pc image table args fit yes
  next no => simp only [if_neg no]; exact r.from3 h names pc image table args fit small

end Discv5.ENRDecode.X86_64
