import ImportedProofs.Secp256k1Sign.InitKey
import ImportedProofs.Secp256k1Sign.RecordChangeTable

namespace Discv5.Init

open EthLibIdentity.Cryptography.Secp256k1
open EntrySet (Entry)
open SetEndpoint
open RecordBuild (Input)
open RecordBuild.Change (Ordered)

set_option maxRecDepth 20000
set_option maxHeartbeats 1800000
attribute [local irreducible] Point.mul

def Small (e : Entry) := 0 < e.key.length ∧ e.key.length ≤ 9 ∧ e.value.length ≤ 33

theorem Small.valid {e : Entry} (h : Small e) : e.Valid :=
  ⟨h.1,Nat.le_trans h.2.1 (by decide),Nat.le_trans h.2.2 (by decide)⟩

theorem writes_small (c : Config) : c.writes.length ≤ 2 ∧ ∀ e ∈ c.writes, Small e := by
  let q := BitVec.ofNat 64 c.port.toNat
  have short : c.port.toNat < 65536 := c.port.toNat_lt
  have fit : q.toNat < 65536 := by simp [q,BitVec.toNat_ofNat,short]
  have same : UInt16.ofNat q.toNat = c.port := by simp [q,BitVec.toNat_ofNat]
  have port : (abiPortBytes q).length ≤ 33 := by
    unfold abiPortBytes
    split
    · decide
    · split <;> simp
  unfold Config.writes
  split
  · rw [← same,← abi_ipv4_ethlib _ q fit,abiIPv4Entries,ipv4_entries]
    simp only [if_true,List.cons_append,List.nil_append]
    have ip : Small ⟨EthLib.Networking.Enr.KEY_IP.data.toList,(c.address.take 4).toArray.toList⟩ :=
      ⟨by dsimp only; decide,by dsimp only; decide,by simp⟩
    split
    · exact ⟨by simp,by simpa only [List.mem_singleton,forall_eq] using ip⟩
    · refine ⟨by simp,?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      exact ⟨ip,by dsimp only; decide,by dsimp only; decide,port⟩
  split
  · rw [← same,← abi_ipv6_ethlib _ q fit,abiIPv6Entries,ipv6_entries]
    simp only [if_true,List.cons_append,List.nil_append]
    have ip : Small ⟨EthLib.Networking.Enr.KEY_IP6.data.toList,c.address.toArray.toList⟩ :=
      ⟨by dsimp only; decide,by dsimp only; decide,by simp⟩
    split
    · exact ⟨by simp,by simpa only [List.mem_singleton,forall_eq] using ip⟩
    · refine ⟨by simp,?_⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
      exact ⟨ip,by dsimp only; decide,by dsimp only; decide,port⟩
  · simp

def idEntry : Entry := ⟨"id".toUTF8.data.toList, "v4".toUTF8.data.toList⟩
def publicEntry (d : Fn) : Entry :=
  ⟨"secp256k1".toUTF8.data.toList,(Point.mul d Point.generator).encodeCompressed.data.toList⟩

def base (c : Config) (d : Fn) : Input := ⟨c.seq,[idEntry,publicEntry d]⟩

theorem insert_id : EntrySet.update [] idEntry = (.inserted 0,[idEntry]) := rfl

theorem insert_public (d : Fn) :
    EntrySet.update [idEntry] (publicEntry d) = (.inserted 1,[idEntry,publicEntry d]) := by
  have eq : EntrySet.decideUpdate [idEntry] "secp256k1".toUTF8.data.toList = .inserted 1 := by
    decide +kernel
  rw [EntrySet.update,show (publicEntry d).key = "secp256k1".toUTF8.data.toList from rfl,eq]
  rfl

variable {c : Config} {d : Fn}

theorem base_small (ok : c.scalar = some d) : ∀ e ∈ (base c d).entries, Small e := by
  simp only [base,List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq]
  refine ⟨⟨by decide,by decide,by decide⟩,?_,?_,?_⟩
  · change 0 < "secp256k1".toUTF8.data.toList.length
    decide
  · change "secp256k1".toUTF8.data.toList.length ≤ 9
    decide
  · change (Point.mul d Point.generator).encodeCompressed.data.toList.length ≤ 33
    rw [Array.length_toList]
    exact le_of_eq (sizes ok).1

theorem ordered (ok : c.scalar = some d) : Ordered (c.record d) := by
  have first : Ordered (base c d) := by
    refine ⟨⟨by exact (show 2 ≤ EntrySet.capacity by decide),fun e mem => (base_small ok e mem).valid⟩,?_⟩
    change [idEntry,publicEntry d].Pairwise KeyBefore
    rw [List.pairwise_cons]
    refine ⟨?_,List.pairwise_singleton ..⟩
    simp only [List.mem_singleton,forall_eq]
    rw [key_before]
    change "id".toUTF8.data.toList < "secp256k1".toUTF8.data.toList
    decide +kernel
  exact RecordBuild.Change.table_preserved (writes := c.writes) first
    (fun e mem => ((writes_small c).2 e mem).valid)

end Discv5.Init
