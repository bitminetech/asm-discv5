import ImportedProofs.Secp256k1Sign.RecordOutcome
import Proofs.Discv5SetEndpointTable
import Proofs.Discv5SetEndpointABI
import Reference.Discv5EmitRecord

namespace Discv5.RecordBuild.Change

open Discv5.EntrySet (Entry)
open Discv5.SetEndpoint (KeyBefore RawTable rawUpdate)
open EthLibIdentity.Cryptography.Secp256k1 (Fn ofBytesBE)
open Discv5.Imported.Secp256k1Sign.Supplier (report record_call)
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
attribute [local irreducible] RecordBuild.reference signRecord build

variable {x : Input} {sk : Vector UInt8 32}

/-- SET_ENTRY has one write. SET_ENDPOINT first writes the IP and optionally
the UDP port. The caller has already validated the event and reserved keys. -/
inductive Request where
  | entry (item : Entry)
  | ipv4 (ip : Vector UInt8 4) (port : UInt16)
  | ipv6 (ip : Vector UInt8 16) (port : UInt16)

def Request.writes : Request → List Entry
  | .entry item => [item]
  | .ipv4 ip port => SetEndpoint.ipv4Entries ip port
  | .ipv6 ip port => SetEndpoint.ipv6Entries ip port

def Request.Valid : Request → Prop
  | .entry item => item.Valid ∧ (OwnedKey.ownedKeys.contains (item.key.map UInt8.toBitVec)) = false
  | _ => True

variable {writes : List Entry}

def Ordered (x : Input) := x.Valid ∧ x.entries.Pairwise KeyBefore

def next (x : Input) (writes : List Entry) : Input :=
  ⟨x.seq + 1,(SetEndpoint.update x.entries writes).2⟩

def full (x : Input) (writes : List Entry) := (SetEndpoint.update x.entries writes).1

theorem singleton (table : List Entry) (item : Entry) :
    SetEndpoint.update table [item] =
      (decide ((EntrySet.update table item).1 = .full), (EntrySet.update table item).2) := by
  simp [SetEndpoint.update]

private theorem preserved (ws : List Entry) (valid : ∀ e ∈ ws, e.Valid) (state : RawTable)
    (size : state.entries.length ≤ EntrySet.capacity)
    (items : ∀ e ∈ state.entries, e.Valid) (order : state.entries.Pairwise KeyBefore) :
    let rows := (ws.foldl SetEndpoint.rawStep state).entries
    rows.length ≤ EntrySet.capacity ∧ (∀ e ∈ rows, e.Valid) ∧ rows.Pairwise KeyBefore := by
  induction ws generalizing state with
  | nil => exact ⟨size,items,order⟩
  | cons e ws ih =>
    exact ih (fun i h => valid i (List.mem_cons_of_mem _ h)) (SetEndpoint.rawStep state e)
      (SetEndpoint.update_length size)
      (SetEndpoint.update_valid items (valid e List.mem_cons_self))
      (SetEndpoint.update_sorted order)

theorem table_preserved (before : Ordered x) (valid : ∀ e ∈ writes, e.Valid) :
    Ordered (next x writes) := by
  have proof := preserved writes valid ⟨false,x.entries,fun _ _ => 0⟩ before.1.1 before.1.2 before.2
  rw [Ordered,next,← SetEndpoint.raw_update_abstract x.entries (fun _ _ => 0) writes]
  exact ⟨⟨proof.1,proof.2.1⟩,proof.2.2⟩

theorem byte_table (old : Nat → Nat → UInt8) :
    (rawUpdate x.entries old writes).failed = full x writes ∧
      (rawUpdate x.entries old writes).entries = (next x writes).entries := by
  have h := SetEndpoint.raw_update_abstract x.entries old writes
  exact ⟨congrArg Prod.fst h,congrArg Prod.snd h⟩

open SetEndpoint (abi_ipv4_ethlib abi_ipv6_ethlib abiIPv4Entries abiIPv6Entries abiPortBytes
  ipv4_entries ipv6_entries)

private theorem port_limit (port : BitVec 64) : (abiPortBytes port).length ≤ EntrySet.valueCapacity := by
  unfold abiPortBytes
  split
  · decide
  · split <;> simp [EntrySet.valueCapacity]

private theorem pair_valid (key val : List UInt8) (positive : 0 < key.length)
    (short : key.length ≤ EntrySet.keyCapacity) (fits : val.length ≤ EntrySet.valueCapacity) :
    (⟨key,val⟩ : Entry).Valid := ⟨positive,short,fits⟩

private theorem as_port (p : UInt16) :
    let q := BitVec.ofNat 64 p.toNat
    q.toNat < 65536 ∧ UInt16.ofNat q.toNat = p := by
  have small : p.toNat < 65536 := p.toNat_lt
  simp [BitVec.toNat_ofNat,small]

theorem Request.valid_writes {req : Request} (allowed : req.Valid) :
    ∀ e ∈ req.writes, e.Valid := by
  cases req with
  | entry item =>
    simp only [Request.writes,List.mem_singleton]
    exact fun e eq => eq.symm ▸ allowed.1
  | ipv4 ip port =>
    let q := BitVec.ofNat 64 port.toNat
    obtain ⟨fits,val⟩ := as_port port
    rw [Request.writes,← val,← abi_ipv4_ethlib ip q fits,abiIPv4Entries,ipv4_entries]
    simp only [if_true,List.cons_append,List.nil_append,List.mem_cons]
    rintro e (rfl|other)
    · exact pair_valid _ _ (by decide) (by decide) (by simp [EntrySet.valueCapacity])
    · split at other
      · contradiction
      · rw [List.mem_singleton] at other
        subst e
        exact pair_valid _ _ (by decide) (by decide) (port_limit q)
  | ipv6 ip port =>
    let q := BitVec.ofNat 64 port.toNat
    obtain ⟨fits,val⟩ := as_port port
    rw [Request.writes,← val,← abi_ipv6_ethlib ip q fits,abiIPv6Entries,ipv6_entries]
    simp only [if_true,List.cons_append,List.nil_append,List.mem_cons]
    rintro e (rfl|other)
    · exact pair_valid _ _ (by decide) (by decide) (by simp [EntrySet.valueCapacity])
    · split at other
      · contradiction
      · rw [List.mem_singleton] at other
        subst e
        exact pair_valid _ _ (by decide) (by decide) (port_limit q)

theorem increment (x : Input) (ws : List Entry) :
    (next x ws).seq.toBitVec = x.seq.toBitVec + 1 := rfl

theorem undo (x : Input) (ws : List Entry) :
    (next x ws).seq.toBitVec - 1 = x.seq.toBitVec := by rw [increment,BitVec.add_sub_cancel]

end Discv5.RecordBuild.Change
