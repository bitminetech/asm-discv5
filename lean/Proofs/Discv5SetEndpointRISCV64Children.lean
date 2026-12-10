import Proofs.Discv5SetEndpointRISCV64Invoke
import Models.Discv5SetEndpointRISCV64Native

namespace Discv5.SetEndpoint.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Discv5.LogDistance.RISCV64 (Machine Site Encoding)
set_option maxRecDepth 100000
set_option maxHeartbeats 10000000

theorem entry_execute {site : Site} (member : site ∈ Discv5.EntrySet.RISCV64.sites) :
    execute site.instr = Discv5.EntrySet.RISCV64.execute site.instr := by
  simp only [Discv5.EntrySet.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem copy_execute {site : Discv5.LoadBE.RISCV64.Site} (member : site ∈ Discv5.Copy.RISCV64.sites) :
    execute site.instr = Discv5.Copy.RISCV64.executeLeaf site.instr := by
  simp only [Discv5.Copy.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem store_execute {site : Discv5.LoadBE.RISCV64.Site} (member : site ∈ Discv5.StoreBE.RISCV64.sites) :
    execute site.instr = Discv5.StoreBE.RISCV64.executeLeaf site.instr := by
  simp only [Discv5.StoreBE.RISCV64.sites,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

private def nativeEncoding : Discv5.LoadBE.RISCV64.Encoding → Encoding
  | .compressed word => .compressed word
  | .base word => .base word

private theorem encoding_fetch (e : Discv5.LoadBE.RISCV64.Encoding) :
    (nativeEncoding e).fetchResult = e.fetchResult := by cases e <;> rfl
private theorem encoding_decode (e : Discv5.LoadBE.RISCV64.Encoding) :
    (nativeEncoding e).decode = e.decode := by cases e <;> rfl
private theorem encoding_width (e : Discv5.LoadBE.RISCV64.Encoding) :
    (nativeEncoding e).width = e.width := by cases e <;> rfl

theorem copy_native {base : BitVec 64} {s t : Machine} {trace : List Discv5.Copy.RISCV64.Access}
    (run : Discv5.Copy.RISCV64.Retires base s trace t) : NativeRetires s trace.length t := by
  induction run with
  | done => exact .done _
  | @next before after final tail site member pc fetched decoded retired kept rest ih =>
    have same : retireDecoded site.encoding.width site.instr =
        Discv5.Copy.RISCV64.retireDecoded site.encoding.width site.instr := by
      simp only [retireDecoded,Discv5.Copy.RISCV64.retireDecoded,copy_execute member]
      rfl
    have fetched' : (fetch ()).run before = .ok (nativeEncoding site.encoding).fetchResult before := by
      simpa only [encoding_fetch] using fetched
    have decoded' : (nativeEncoding site.encoding).decode.run before = .ok site.instr before := by
      simpa only [encoding_decode] using decoded
    have retired' : (retireDecoded (nativeEncoding site.encoding).width site.instr).run before = .ok true after := by
      simpa only [encoding_width,same] using retired
    exact .next (.step _ _ fetched' decoded' retired') ih

theorem store_native {base : BitVec 64} {s t : Machine} {trace : List Discv5.StoreBE.RISCV64.Access}
    (run : Discv5.StoreBE.RISCV64.Retires base s trace t) : NativeRetires s trace.length t := by
  induction run with
  | done => exact .done _
  | @next before after final tail site member pc fetched decoded retired kept rest ih =>
    have same : retireDecoded site.encoding.width site.instr =
        Discv5.StoreBE.RISCV64.retireDecoded site.encoding.width site.instr := by
      simp only [retireDecoded,Discv5.StoreBE.RISCV64.retireDecoded,store_execute member]
      rfl
    have fetched' : (fetch ()).run before = .ok (nativeEncoding site.encoding).fetchResult before := by
      simpa only [encoding_fetch] using fetched
    have decoded' : (nativeEncoding site.encoding).decode.run before = .ok site.instr before := by
      simpa only [encoding_decode] using decoded
    have retired' : (retireDecoded (nativeEncoding site.encoding).width site.instr).run before = .ok true after := by
      simpa only [encoding_width,same] using retired
    exact .next (.step _ _ fetched' decoded' retired') ih

theorem entry_native {base stop : BitVec 64} {s t : Machine} {trace : List Discv5.EntrySet.RISCV64.Access}
    (run : Discv5.EntrySet.RISCV64.Replay base stop s trace t) : NativeRetires s trace.length t := by
  induction run with
  | done => exact .done _
  | next i pc inside fetched decoded retired rest ih =>
    have member : Discv5.EntrySet.RISCV64.siteAt i ∈ Discv5.EntrySet.RISCV64.sites := List.getElem_mem i.isLt
    have same : retireDecoded (Discv5.EntrySet.RISCV64.siteAt i).encoding.width
        (Discv5.EntrySet.RISCV64.siteAt i).instr =
        Discv5.EntrySet.RISCV64.retireDecoded (Discv5.EntrySet.RISCV64.siteAt i).encoding.width
          (Discv5.EntrySet.RISCV64.siteAt i).instr := by
      simp only [retireDecoded,Discv5.EntrySet.RISCV64.retireDecoded,entry_execute member]
      rfl
    exact .next (.step _ _ fetched decoded (same ▸ retired)) ih
  | copy offset linked pc inside callerLink executed returned rest ih =>
    simpa only [List.length_append,List.length_map] using (copy_native executed.retires).append ih

theorem Replay.native {p : Discv5.Bucket.RISCV64.Placement} {base stop : BitVec 64}
    {s t : Machine} {trace : List Event} (run : Replay p base stop s trace t) :
    NativeRetires s trace.length t := by
  induction run with
  | done => exact .done _
  | next i pc inside fetched decoded retired rest ih => exact .next (.step _ _ fetched decoded retired) ih
  | entrySet offset call pc inside callerLink ready executed returned rest ih =>
    simpa only [List.length_append,List.length_map] using (entry_native executed.1).append ih
  | storeBE pc inside callerLink ready executed returned rest ih =>
    simpa only [List.length_append,List.length_map] using (store_native executed.retires).append ih

theorem copy_guarded {base stop : BitVec 64} {s t : Machine} {trace : List Discv5.Copy.RISCV64.Access}
    (away : ∀ site ∈ Discv5.Copy.RISCV64.sites, base + BitVec.ofNat 64 site.offset ≠ stop)
    (run : Discv5.Copy.RISCV64.Retires base s trace t) : NativeRun stop s trace.length t := by
  induction run with
  | done => exact .done _
  | @next before after final tail site member pc fetched decoded retired kept rest ih =>
    have same : retireDecoded site.encoding.width site.instr =
        Discv5.Copy.RISCV64.retireDecoded site.encoding.width site.instr := by
      simp only [retireDecoded,Discv5.Copy.RISCV64.retireDecoded,copy_execute member]
      rfl
    have fetched' : (fetch ()).run before = .ok (nativeEncoding site.encoding).fetchResult before := by
      simpa only [encoding_fetch] using fetched
    have decoded' : (nativeEncoding site.encoding).decode.run before = .ok site.instr before := by
      simpa only [encoding_decode] using decoded
    have retired' : (retireDecoded (nativeEncoding site.encoding).width site.instr).run before = .ok true after := by
      simpa only [encoding_width,same] using retired
    exact .next (by intro eq; exact away site member (Option.some.inj (pc.symm.trans eq))) (.step _ _ fetched' decoded' retired') ih

theorem store_guarded {base stop : BitVec 64} {s t : Machine} {trace : List Discv5.StoreBE.RISCV64.Access}
    (away : ∀ site ∈ Discv5.StoreBE.RISCV64.sites, base + BitVec.ofNat 64 site.offset ≠ stop)
    (run : Discv5.StoreBE.RISCV64.Retires base s trace t) : NativeRun stop s trace.length t := by
  induction run with
  | done => exact .done _
  | @next before after final tail site member pc fetched decoded retired kept rest ih =>
    have same : retireDecoded site.encoding.width site.instr =
        Discv5.StoreBE.RISCV64.retireDecoded site.encoding.width site.instr := by
      simp only [retireDecoded,Discv5.StoreBE.RISCV64.retireDecoded,store_execute member]
      rfl
    have fetched' : (fetch ()).run before = .ok (nativeEncoding site.encoding).fetchResult before := by
      simpa only [encoding_fetch] using fetched
    have decoded' : (nativeEncoding site.encoding).decode.run before = .ok site.instr before := by
      simpa only [encoding_decode] using decoded
    have retired' : (retireDecoded (nativeEncoding site.encoding).width site.instr).run before = .ok true after := by
      simpa only [encoding_width,same] using retired
    exact .next (by intro eq; exact away site member (Option.some.inj (pc.symm.trans eq))) (.step _ _ fetched' decoded' retired') ih

theorem entry_guarded {base childStop stop : BitVec 64} {s t : Machine} {trace : List Discv5.EntrySet.RISCV64.Access}
    (awayEntry : ∀ i : Discv5.EntrySet.RISCV64.SiteIndex, Discv5.EntrySet.RISCV64.sitePC base i ≠ stop)
    (awayCopy : ∀ site ∈ Discv5.Copy.RISCV64.sites, Discv5.EntrySet.RISCV64.copyPC base + BitVec.ofNat 64 site.offset ≠ stop)
    (run : Discv5.EntrySet.RISCV64.Replay base childStop s trace t) : NativeRun stop s trace.length t := by
  induction run with
  | done => exact .done _
  | next i pc inside fetched decoded retired rest ih =>
    have member : Discv5.EntrySet.RISCV64.siteAt i ∈ Discv5.EntrySet.RISCV64.sites := List.getElem_mem i.isLt
    have same : retireDecoded (Discv5.EntrySet.RISCV64.siteAt i).encoding.width
        (Discv5.EntrySet.RISCV64.siteAt i).instr =
        Discv5.EntrySet.RISCV64.retireDecoded (Discv5.EntrySet.RISCV64.siteAt i).encoding.width
          (Discv5.EntrySet.RISCV64.siteAt i).instr := by
      simp only [retireDecoded,Discv5.EntrySet.RISCV64.retireDecoded,entry_execute member]
      rfl
    exact .next (by intro eq; exact awayEntry i (Option.some.inj (pc.symm.trans eq))) (.step _ _ fetched decoded (same ▸ retired)) ih
  | copy offset linked pc inside callerLink executed returned rest ih =>
    simpa only [List.length_append,List.length_map] using (copy_guarded awayCopy executed.retires).append ih


end Discv5.SetEndpoint.RISCV64
