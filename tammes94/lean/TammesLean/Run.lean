import TammesSearch

namespace Tammes.Search

/-- The whole search, run as compiled code on all cores. -/
theorem search_ok : searchAll 16 400 = true := by native_decide

end Tammes.Search
